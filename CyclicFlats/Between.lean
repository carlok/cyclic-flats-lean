import CyclicFlats.Indep

/-!
# Bases between two sets

For an independent set `I ⊆ X` the pieces of the tiling given by the recursion are treated from
left to right. The state records a set `Z` between `I` and `X` (`St`). The result is
`exists_base_between`.
-/

open Filter Set

namespace CyclicFlats

variable {S : Set Piece}

/-- The state after the initial segment `q` of the tiling: `Z` fits `q`, all its values are at
most `0`, the level `σ` is tight, `Z ⊆ X` below `σ` and `X ⊆ Z` above `σ`. -/
structure St (I X : Set Pt) (q s₁ : List Piece) (σ : L) (Z : Set Pt) : Prop where
  path : Path s₁ ⊥ σ
  pre : ∃ s₂, q = s₁ ++ s₂
  sub : I ⊆ Z
  below : ∀ x ∈ Z, x ∈ F σ → x ∈ X
  above : ∀ x ∈ X, x ∉ F σ → x ∈ Z
  fit : ∀ P ∈ q, FitP P Z
  le : ∀ a b, q = a ++ b → V a Z 0
  tight : ¬ V s₁ Z (-1)

lemma V_congr {p : List Piece} {u w : L} (h : Path p u w) {B B' : Set Pt}
    (he : ∀ x ∈ int u w, x ∈ B ↔ x ∈ B') (z : ℤ) : V p B z ↔ V p B' z := by
  unfold V; rw [val_congr h he]

lemma St.le_level {I X Z : Set Pt} {q s₁ : List Piece} {σ v : L} (h : St I X q s₁ σ Z)
    (hq : Path q ⊥ v) : σ ≤ v := by
  obtain ⟨s₂, rfl⟩ := h.pre
  obtain ⟨m, h1, h2⟩ := path_append.1 hq
  obtain rfl := h1.end_eq h.path
  exact h2.le

lemma sub_bound_one {p : List Piece} {B : Set Pt} (h : ∀ P ∈ p, FitP P B) :
    Sub fun n ↦ bound (val p B) n + 1 := (sub_bound (sub_val h)).add (sub_const 1)

/-- A large set on the last piece makes the value positive. -/
lemma not_V_rep {p : List Piece} {P : Piece} {u : L} (hp : Path p u P.a) {Z W : Set Pt}
    (hW : W ⊆ int P.a P.b)
    (h : ∀ᶠ n in atTop, ((bound (val p Z) n + 1 : ℕ) : ℤ) ≤ size P.G n W) :
    ¬ V (p ++ [P]) (rep P Z W) 0 := by
  unfold V
  rw [val_rep hp (show Path [] P.b P.b from rfl) hW]
  exact not_le_concat (h.mono fun n hn ↦ by push_cast at hn; exact hn)

lemma prefix_snoc {q a b : List Piece} {P : Piece} (h : q ++ [P] = a ++ b) :
    (∃ s, q = a ++ s ∧ b ≠ []) ∨ (a = q ++ [P] ∧ b = []) := by
  rcases List.eq_nil_or_concat b with rfl | ⟨b, R, rfl⟩
  · exact Or.inr ⟨by simpa using h.symm, rfl⟩
  · rw [List.concat_eq_append, ← List.append_assoc] at h
    obtain ⟨h1, -⟩ := List.append_inj' h rfl
    exact Or.inl ⟨b, h1, by simp⟩

/-- The end of the process: top up the last piece. -/
lemma St.finish (hS : Final S) {T : List Piece} (hin : In S T) (hT : Path T ⊥ ⊤) {I X Z : Set Pt}
    {s₁ : List Piece} {σ : L} (h : St I X T s₁ σ Z) : BaseBetween S I X := by
  obtain ⟨s₂, hs⟩ := h.pre
  by_cases htop : V T Z (-1)
  swap
  · exact ⟨T, Z, s₁, s₂, σ, ⟨hin, hT, h.fit, h.le, htop⟩, hs, h.path, h.tight, h.sub, h.below,
      h.above⟩
  rcases List.eq_nil_or_concat s₂ with rfl | ⟨t, P, rfl⟩
  · rw [List.append_nil] at hs
    exact absurd (hs ▸ htop) h.tight
  have hT' : T = (s₁ ++ t) ++ P :: [] := by rw [hs]; simp
  obtain ⟨v, hp, hv, hr⟩ := path_append.1 (hT' ▸ hT)
  rw [← hv] at hp
  have hσ : σ ≤ P.a := by
    obtain ⟨m, h1, h2⟩ := path_append.1 hp
    obtain rfl := h1.end_eq h.path
    exact h2.le
  have hfit : ∀ Q ∈ s₁ ++ t, FitP Q Z := fun Q hQ ↦ h.fit Q (by
    rw [hT']; exact List.mem_append_left _ hQ)
  have hfP := h.fit P (by rw [hT']; simp)
  have hgap : ¬ Small (int P.a P.b \ cut P Z) := fun hs' ↦
    (hS.good P (hin P (by rw [hT']; simp))).left P.b P.lt le_rfl
      ((hs'.union hfP.small1).mono fun x hx ↦ by
        by_cases hxZ : x ∈ cut P Z
        exacts [Or.inr ⟨hxZ, hx.2⟩, Or.inl ⟨hx.1, hxZ⟩])
  obtain ⟨Y₀, y1, y2, y3, y4, y5⟩ := exists_large (T := P.G) (cut_sub P Z) hfP.small1 hfP.small2
    hgap (sub_bound_one hfit)
  obtain ⟨B₀, b1, b2, b3, b4⟩ := interp hp hr (Z := Z) y1 y2 hfP.small2 y3
    (fun a b hab ↦ h.le a (b ++ [P]) (by rw [hT', hab]; simp))
    (by rw [rep_cut, ← hT']; exact h.le T [] (by simp))
    (fun hV ↦ not_V_rep hp y2 y5 (hV.mono_z (by omega)))
  have hB₀ : B₀ ⊆ int P.a P.b := b2.trans y2
  have hoff : ∀ x ∈ F P.a, x ∈ rep P Z B₀ ↔ x ∈ Z := fun x hx ↦
    mem_rep_of_notMem hB₀ fun hxP ↦ hxP.2 hx
  have hsub : Z ⊆ rep P Z B₀ := fun x hx ↦ by
    by_cases hxP : x ∈ int P.a P.b
    exacts [Or.inr (b1 ⟨hx, hxP⟩), Or.inl ⟨hx, hxP⟩]
  refine ⟨T, rep P Z B₀, s₁, t.concat P, σ, ⟨hin, hT, ?_, fun a b hab ↦ ?_, ?_⟩, hs, h.path, ?_,
    h.sub.trans hsub, fun x hx hxs ↦ h.below x ((hoff x (F_mono hσ hxs)).1 hx) hxs,
    fun x hx hxs ↦ hsub (h.above x hx hxs)⟩
  · rw [hT']
    exact fit_rep hp hr hB₀ hfit (by simp) (y3.mono (sdiff_subset_sdiff_left b2))
      (hfP.small2.mono (sdiff_subset_sdiff_right b1))
  · rcases prefix_snoc (hT'.symm.trans hab) with ⟨s, h1, -⟩ | ⟨h1, -⟩
    · obtain ⟨m, h2, h3⟩ := path_append.1 (h1 ▸ hp)
      exact (V_congr h2 (fun x hx ↦ hoff x (F_mono h3.le hx.1)) 0).2 (h.le a b hab)
    · rw [h1]; exact b3
  · rw [hT']; exact b4
  · rw [V_congr h.path fun x hx ↦ hoff x (F_mono hσ hx.1)]; exact h.tight

/-- One step of the process, on a piece that `X` almost contains. -/
lemma St.step (hS : Final S) {T q r : List Piece} {P : Piece} (hin : In S T) (hT : Path T ⊥ ⊤)
    (hTq : T = q ++ P :: r) {I X Z : Set Pt} (hI : Ind S I)
    (hI1 : ∀ Q ∈ T, LeS I Q.G Q.a Q.b) (hX : Small (P.G \ X)) {s₁ : List Piece} {σ : L}
    (h : St I X q s₁ σ Z) (hZX : Z ⊆ X) :
    ∃ s₁' σ' Z', St I X (q ++ [P]) s₁' σ' Z' ∧ Z' ⊆ X := by
  obtain ⟨v, hp, hv, hr⟩ := path_append.1 (hTq ▸ hT)
  rw [← hv] at hp
  have hσ : σ ≤ P.a := h.le_level hp
  have hPT : P ∈ T := by rw [hTq]; simp
  have hZP : ∀ x ∈ int P.a P.b, x ∈ Z ↔ x ∈ X := fun x hx ↦
    ⟨fun h ↦ hZX h, fun hxX ↦ h.above x hxX fun hxs ↦ hx.2 (F_mono hσ hxs)⟩
  have hpP : Path (q ++ [P]) ⊥ P.b := path_append.2 ⟨P.a, hp, path_single P⟩
  have hqT : ∀ Q ∈ q ++ [P], Q ∈ T := fun Q hQ ↦ by
    rw [hTq, show q ++ P :: r = (q ++ [P]) ++ r by simp]; exact List.mem_append_left _ hQ
  by_cases hcase : FitP P Z ∧ V (q ++ [P]) Z 0
  · obtain ⟨s₂, hs⟩ := h.pre
    refine ⟨s₁, σ, Z, ⟨h.path, ⟨s₂ ++ [P], by rw [hs]; simp⟩, h.sub, h.below, h.above, ?_, ?_,
      h.tight⟩, hZX⟩
    · intro Q hQ
      rcases List.mem_append.1 hQ with hQ | hQ
      · exact h.fit Q hQ
      · rw [List.mem_singleton.1 hQ]; exact hcase.1
    · intro a b hab
      rcases prefix_snoc hab with ⟨s, h1, -⟩ | ⟨h1, -⟩
      · exact h.le a s h1
      · rw [h1]; exact hcase.2
  -- a set `U` with an excess at the end of `P`
  have hU : ∃ U, I ⊆ U ∧ U ⊆ X ∧ (∀ x ∉ int P.a P.b, x ∈ U ↔ x ∈ Z) ∧ FitP P U ∧
      ¬ V (q ++ [P]) U 0 := by
    by_cases hf : FitP P Z
    · exact ⟨Z, h.sub, hZX, fun _ _ ↦ Iff.rfl, hf, fun hV ↦ hcase ⟨hf, hV⟩⟩
    have c1 : Small ((cut P I ∪ (cut P X ∩ P.G)) \ P.G) := by
      refine Small.mono (hI1 P hPT) ?_
      rintro x ⟨hx | hx, hxG⟩
      exacts [⟨⟨hx.1, hxG⟩, hx.2⟩, absurd hx.2 hxG]
    have c2 : Small (P.G \ (cut P I ∪ (cut P X ∩ P.G))) := hX.mono fun x hx ↦
      ⟨hx.1, fun hxX ↦ hx.2 (Or.inr ⟨⟨hxX, P.sub hx.1⟩, hx.1⟩)⟩
    have c3 : cut P I ∪ (cut P X ∩ P.G) ⊆ cut P X :=
      union_subset (inter_subset_inter_left _ (h.sub.trans hZX)) inter_subset_left
    have c4 : ¬ Small (cut P X \ (cut P I ∪ (cut P X ∩ P.G))) := fun hs ↦ by
      refine hf ⟨(hs.union c1).mono ?_, hX.mono ?_⟩
      · rintro x ⟨⟨hx, hxG⟩, hxi⟩
        by_cases hx0 : x ∈ cut P I ∪ (cut P X ∩ P.G)
        exacts [Or.inr ⟨hx0, hxG⟩, Or.inl ⟨⟨hZX hx, hxi⟩, hx0⟩]
      · rintro x ⟨⟨hx, hxZ⟩, hxi⟩
        exact ⟨hx, fun hxX ↦ hxZ ((hZP x hxi).2 hxX)⟩
    obtain ⟨W, w1, w2, w3, w4, w5⟩ := exists_large c3 c1 c2 c4 (sub_bound_one h.fit)
    have hW : W ⊆ int P.a P.b := w2.trans (cut_sub _ _)
    refine ⟨rep P Z W, fun x hx ↦ ?_, ?_, fun x hx ↦ mem_rep_of_notMem hW hx, fit_of w3 w4,
      not_V_rep hp hW w5⟩
    · by_cases hxP : x ∈ int P.a P.b
      exacts [Or.inr (w1 (Or.inl ⟨hx, hxP⟩)), Or.inl ⟨h.sub hx, hxP⟩]
    · rintro x (hx | hx)
      exacts [hZX hx.1, (w2 hx).1]
  obtain ⟨U, u1, u2, u3, u4, u5⟩ := hU
  have hoff : ∀ x ∈ F P.a, x ∈ U ↔ x ∈ Z := fun x hx ↦ u3 x fun hxP ↦ hxP.2 hx
  have hUfit : ∀ Q ∈ q ++ [P], FitP Q U := by
    intro Q hQ
    rcases List.mem_append.1 hQ with hQ | hQ
    · exact (h.fit Q hQ).congr fun x hx ↦ (hoff x (F_mono (hp.mem_le hQ).2 hx.1)).symm
    · rw [List.mem_singleton.1 hQ]; exact u4
  have hUle : ∀ a b, q ++ [P] = a ++ b → b ≠ [] → V a U 0 := by
    intro a b hab hb
    rcases prefix_snoc hab with ⟨s, h1, -⟩ | ⟨-, h1⟩
    · obtain ⟨m, h2, h3⟩ := path_append.1 (h1 ▸ hp)
      exact (V_congr h2 (fun x hx ↦ hoff x (F_mono h3.le hx.1)) 0).2 (h.le a s h1)
    · exact absurd h1 hb
  -- a set `W₀` without excess
  have hW : ∃ W₀, I ⊆ W₀ ∧ W₀ ⊆ U ∧ (∀ Q ∈ q ++ [P], FitP Q W₀) ∧ V (q ++ [P]) W₀ 0 := by
    by_cases hIf : ∀ Q ∈ q ++ [P], Small (Q.G \ I)
    · have hIfit : ∀ Q ∈ q ++ [P], FitP Q I := fun Q hQ ↦
        ⟨hI1 Q (hqT Q hQ), Small.mono (hIf Q hQ) inter_subset_left⟩
      exact ⟨I, Subset.rfl, u1, hIfit, hI.le hS hin hT (q ++ [P]) r (by rw [hTq]; simp) hIfit⟩
    push Not at hIf
    obtain ⟨Q, hQ, hQI⟩ := hIf
    obtain ⟨q₁, q₂, hqq, k1, k2⟩ := hpP.split_mem hQ
    have hfQ := hUfit Q hQ
    have hf1 : ∀ R ∈ q₁, FitP R U := fun R hR ↦ hUfit R (by rw [hqq]; simp [hR])
    have hf2 : ∀ R ∈ q₂, FitP R U := fun R hR ↦ hUfit R (by rw [hqq]; simp [hR])
    obtain ⟨W, w1, w2, w3, w4, w5⟩ := exists_deep (T := Q.G) (I := cut Q I) (Y := cut Q U)
      (inter_subset_inter_left _ u1) hfQ.small1 hfQ.small2 (fun hs ↦ hQI
        ((hs.union hfQ.small2).mono fun x hx ↦ by
          by_cases hxU : x ∈ cut Q U
          exacts [Or.inl ⟨hxU, fun h ↦ hx.2 h.1⟩, Or.inr ⟨hx.1, hxU⟩]))
      (sub_id.add (sub_absSum (sub_val hf2)))
    have hW : W ⊆ int Q.a Q.b := w2.trans (cut_sub _ _)
    refine ⟨rep Q U W, fun x hx ↦ ?_, ?_, ?_, ?_⟩
    · by_cases hxQ : x ∈ int Q.a Q.b
      exacts [Or.inr (w1 ⟨hx, hxQ⟩), Or.inl ⟨u1 hx, hxQ⟩]
    · rintro x (hx | hx)
      exacts [hx.1, (w2 hx).1]
    · rw [hqq]; exact fit_rep k1 k2 hW hf1 hf2 w3 w4
    · rw [hqq]
      unfold V
      rw [val_rep k1 k2 hW]
      exact le_deep (hUle q₁ (Q :: q₂) hqq (by simp)) w5 0
  obtain ⟨W₀, a1, a2, a3, a4⟩ := hW
  obtain ⟨W, w1, w2, w3, w4, w5⟩ := interp_multi hpP a2 a3 hUfit hUle a4 u5
  have hlow : ∀ x ∈ F P.b, x ∈ (W ∩ F P.b) ∪ (X \ F P.b) ↔ x ∈ W := fun x hx ↦
    ⟨fun h ↦ h.elim (fun h ↦ h.1) fun h ↦ absurd hx h.2, fun h ↦ Or.inl ⟨h, hx⟩⟩
  have hZfit : ∀ Q ∈ q ++ [P], FitP Q ((W ∩ F P.b) ∪ (X \ F P.b)) := fun Q hQ ↦
    (w3 Q hQ).congr fun x hx ↦ (hlow x (F_mono (hpP.mem_le hQ).2 hx.1)).symm
  refine ⟨q ++ [P], P.b, (W ∩ F P.b) ∪ (X \ F P.b), ⟨hpP, ⟨[], by simp⟩, fun x hx ↦ ?_,
    fun x hx hxb ↦ u2 (w2 ((hlow x hxb).1 hx)), fun x hx hxb ↦ Or.inr ⟨hx, hxb⟩, hZfit,
    fun a b hab ↦ ?_, ?_⟩, ?_⟩
  · by_cases hxb : x ∈ F P.b
    exacts [Or.inl ⟨w1 (a1 hx), hxb⟩, Or.inr ⟨u2 (u1 hx), hxb⟩]
  · by_cases hb : b = []
    · have : a = q ++ [P] := by rw [hab, hb]; simp
      rw [this, V_congr hpP fun x hx ↦ hlow x hx.1]
      exact w4
    · have haq : ∀ Q ∈ a, Q ∈ q ++ [P] := fun Q hQ ↦ by rw [hab]; exact List.mem_append_left _ hQ
      refine (hUle a b hab hb).mono_set (fun Q hQ x hx ↦ ⟨w2 ((hlow x ?_).1 hx.1), hx.2⟩)
        (fun Q hQ ↦ hUfit Q (haq Q hQ)) fun Q hQ ↦ hZfit Q (haq Q hQ)
      exact F_mono (hpP.mem_le (haq Q hQ)).2 hx.2.1
  · rw [V_congr hpP fun x hx ↦ hlow x hx.1]; exact w5
  · rintro x (hx | hx)
    exacts [u2 (w2 hx.1), hx.1]

/-- The step on the first piece that `X` does not almost contain: all later values become `-∞`. -/
lemma St.last {T q r : List Piece} {P : Piece} (hT : Path T ⊥ ⊤) (hTq : T = q ++ P :: r)
    {I X Z : Set Pt} (hIX : I ⊆ X) (hX : ¬ Small (P.G \ X))
    (hXr : ∀ Q ∈ P :: r, LeS X Q.G Q.a Q.b) {s₁ : List Piece} {σ : L} (h : St I X q s₁ σ Z) :
    ∃ Z', St I X T s₁ σ Z' := by
  obtain ⟨v, hp, hv, hr⟩ := path_append.1 (hTq ▸ hT)
  rw [← hv] at hp
  have hσ : σ ≤ P.a := h.le_level hp
  set Z₁ : Set Pt := (Z ∩ F P.a) ∪ ((X ∪ car r) \ F P.a) with hZ₁
  have m1 : ∀ x ∈ F P.a, x ∈ Z₁ ↔ x ∈ Z := fun x hx ↦
    ⟨fun h ↦ h.elim (fun h ↦ h.1) fun h ↦ absurd hx h.2, fun h ↦ Or.inl ⟨h, hx⟩⟩
  have m2 : ∀ x ∉ F P.a, x ∈ Z₁ ↔ x ∈ X ∪ car r := fun x hx ↦
    ⟨fun h ↦ h.elim (fun h ↦ absurd h.2 hx) fun h ↦ h.1, fun h ↦ Or.inr ⟨h, hx⟩⟩
  have hfq : ∀ Q ∈ q, FitP Q Z₁ := fun Q hQ ↦
    (h.fit Q hQ).congr fun x hx ↦ (m1 x (F_mono (hp.mem_le hQ).2 hx.1)).symm
  have hfr : ∀ Q ∈ r, FitP Q Z₁ := by
    intro Q hQ
    have hQP : ∀ x ∈ int Q.a Q.b, x ∉ F P.a := fun x hx hxa ↦
      hx.2 (F_mono (P.lt.le.trans (hr.mem_le hQ).1) hxa)
    obtain ⟨r₁, r₂, hrr, c1, c2⟩ := hr.split_mem hQ
    constructor
    · refine Small.mono (hXr Q (List.mem_cons_of_mem _ hQ)) ?_
      rintro x ⟨⟨hx, hxG⟩, hxi⟩
      rcases (m2 x (hQP x hxi)).1 hx with hx | hx
      · exact ⟨⟨hx, hxG⟩, hxi⟩
      · exact absurd (mem_piece c1 c2 hxi (hrr ▸ hx)) hxG
    · refine small_empty.mono ?_
      rintro x ⟨⟨hx, hxZ⟩, hxi⟩
      exact hxZ ((m2 x (hQP x hxi)).2 (Or.inr (sub_car hQ hx)))
  obtain ⟨B₀, b1, b2, b3, b4, b5⟩ := exists_deep (T := P.G) (I := cut P X) (Y := cut P X ∪ P.G)
    subset_union_left (Small.mono (hXr P List.mem_cons_self) (by
      rintro x ⟨hx | hx, hxG⟩
      exacts [⟨⟨hx.1, hxG⟩, hx.2⟩, absurd hx hxG]))
    (small_empty.mono fun x hx ↦ hx.2 (Or.inr hx.1))
    (fun hs ↦ hX (hs.mono fun x hx ↦ ⟨Or.inr hx.1, fun h ↦ hx.2 h.1⟩))
    (sub_id.add (sub_absSum (sub_val hfr)))
  have hB₀ : B₀ ⊆ int P.a P.b := b2.trans (union_subset (cut_sub _ _) P.sub)
  have hoff : ∀ x ∈ F P.a, x ∈ rep P Z₁ B₀ ↔ x ∈ Z := fun x hx ↦ by
    rw [mem_rep_of_notMem hB₀ fun hxP ↦ hxP.2 hx, m1 x hx]
  have hXsub : ∀ x ∈ X, x ∉ F P.a → x ∈ rep P Z₁ B₀ := fun x hx hxa ↦ by
    by_cases hxP : x ∈ int P.a P.b
    exacts [Or.inr (b1 ⟨hx, hxP⟩), Or.inl ⟨(m2 x hxa).2 (Or.inl hx), hxP⟩]
  obtain ⟨s₂, hs⟩ := h.pre
  refine ⟨rep P Z₁ B₀, h.path, ⟨s₂ ++ P :: r, by rw [hTq, hs]; simp⟩, fun x hx ↦ ?_,
    fun x hx hxs ↦ h.below x ((hoff x (F_mono hσ hxs)).1 hx) hxs, fun x hx hxs ↦ ?_, ?_,
    fun a b hab ↦ ?_, ?_⟩
  · by_cases hxa : x ∈ F P.a
    exacts [(hoff x hxa).2 (h.sub hx), hXsub x (hIX hx) hxa]
  · by_cases hxa : x ∈ F P.a
    exacts [(hoff x hxa).2 (h.above x hx hxs), hXsub x hx hxa]
  · rw [hTq]; exact fit_rep hp hr hB₀ hfq hfr b3 b4
  · rcases prefix_cases hTq hab with ⟨s, h1⟩ | ⟨s, rfl, h1⟩
    · obtain ⟨m, h2, h3⟩ := path_append.1 (h1 ▸ hp)
      exact (V_congr h2 (fun x hx ↦ hoff x (F_mono h3.le hx.1)) 0).2 (h.le a s h1)
    · obtain ⟨m, h2, -⟩ := path_append.1 (h1 ▸ hr)
      unfold V
      rw [val_rep hp h2 hB₀]
      refine le_deep ?_ (b5.mono fun n hn ↦ hn.trans ?_) 0
      · exact (V_congr hp (fun x hx ↦ m1 x hx.1) 0).2 (h.le q [] (by simp))
      · have h3 := absSum_prefix (L₁ := val s Z₁) (L₂ := val b Z₁) n
        rw [← val_append, ← h1] at h3
        push_cast
        omega
  · rw [V_congr h.path fun x hx ↦ hoff x (F_mono hσ hx.1)]; exact h.tight

lemma leS_piece {p : List Piece} {u w : L} (hp : Path p u w) {X : Set Pt} (h : LeS X (car p) u w)
    {Q : Piece} (hQ : Q ∈ p) : LeS X Q.G Q.a Q.b := by
  obtain ⟨p₁, p₂, hpp, c1, c2⟩ := hp.split_mem hQ
  refine Small.mono h ?_
  rintro x ⟨⟨hx, hxG⟩, hxi⟩
  exact ⟨⟨hx, fun hxc ↦ hxG (mem_piece c1 c2 hxi (hpp ▸ hxc))⟩,
    int_mono (hp.mem_le hQ).1 (hp.mem_le hQ).2 hxi⟩

/-- An independent set is almost contained in the pieces of an initial segment that it almost
contains. -/
lemma Ind.leS (hS : Final S) {T : List Piece} (hin : In S T) (hT : Path T ⊥ ⊤) {I : Set Pt}
    (hI : Ind S I) {p₁ : List Piece} {r₁ : List Piece} (hTp : T = p₁ ++ r₁)
    (hs : Small (car p₁ \ I)) : ∀ q r, p₁ = q ++ r → ∀ Q ∈ q, LeS I Q.G Q.a Q.b := by
  intro q
  induction q using List.reverseRecOn with
  | nil => simp
  | append_singleton q P ih =>
    intro r hr Q hQ
    have ih' := ih (P :: r) (by rw [hr]; simp)
    have hG : ∀ R ∈ p₁, Small (R.G \ I) := fun R hR ↦ hs.mono fun x hx ↦ ⟨sub_car hR hx.1, hx.2⟩
    rcases List.mem_append.1 hQ with hQ | hQ
    · exact ih' Q hQ
    rw [List.mem_singleton.1 hQ]
    by_contra hcon
    have hT' : T = q ++ P :: (r ++ r₁) := by rw [hTp, hr]; simp
    obtain ⟨v, hp, hv, -⟩ := path_append.1 (hT' ▸ hT)
    rw [← hv] at hp
    have hfit : ∀ R ∈ q, FitP R I := fun R hR ↦
      ⟨ih' R hR, (hG R (by rw [hr]; simp [hR])).mono inter_subset_left⟩
    obtain ⟨W, w1, w2, w3, w4, w5⟩ := exists_large (T := P.G) (I := cut P I ∩ P.G) (Y := cut P I)
      inter_subset_left (small_empty.mono fun x hx ↦ hx.2 hx.1.2)
      ((hG P (by rw [hr]; simp)).mono fun x hx ↦
        ⟨hx.1, fun hxI ↦ hx.2 ⟨⟨hxI, P.sub hx.1⟩, hx.1⟩⟩)
      (fun h ↦ hcon (h.mono fun x hx ↦ ⟨⟨hx.1.1, hx.2⟩, fun h ↦ hx.1.2 h.2⟩))
      (sub_bound_one hfit)
    have hW : W ⊆ int P.a P.b := w2.trans (cut_sub _ _)
    refine not_V_rep hp hW w5 ?_
    refine (hI.mono (I := rep P I W) ?_).le hS hin hT (q ++ [P]) (r ++ r₁) (by rw [hT']; simp)
      (fit_rep hp (show Path [] P.b P.b from rfl) hW hfit (by simp) w3 w4)
    rintro x (hx | hx)
    exacts [hx.1, (w2 hx).1]

/-- **Bases between two sets.** -/
theorem exists_base_between (hS : Final S) {I X : Set Pt} (hI : Ind S I) (hIX : I ⊆ X) :
    BaseBetween S I X := by
  obtain ⟨p₁, p₂, p₃, t₁, t₂, i1, i2, i3, h1, h2, h3, k1, k2, k3, k4⟩ := hS.tiled I X hIX
  have h12 : Path (p₁ ++ p₂) ⊥ t₂ := path_append.2 ⟨t₁, h1, h2⟩
  have hT : Path ((p₁ ++ p₂) ++ p₃) ⊥ ⊤ := path_append.2 ⟨t₂, h12, h3⟩
  have hin : In S ((p₁ ++ p₂) ++ p₃) := in_append.2 ⟨in_append.2 ⟨i1, i2⟩, i3⟩
  set T := (p₁ ++ p₂) ++ p₃ with hTdef
  have hI1 : ∀ Q ∈ T, LeS I Q.G Q.a Q.b := by
    intro Q hQ
    rcases List.mem_append.1 hQ with hQ | hQ
    · rcases List.mem_append.1 hQ with hQ | hQ
      · exact hI.leS hS hin hT (p₁ := p₁) (r₁ := p₂ ++ p₃) (by rw [hTdef]; simp) k1 p₁ []
          (by simp) Q hQ
      · exact leS_piece h2 k2 hQ
    · exact (leS_piece h3 k4 hQ).mono fun x hx ↦ ⟨⟨hIX hx.1.1, hx.1.2⟩, hx.2⟩
  have key : ∀ q r, T = q ++ r → (∃ s₁ σ Z, St I X T s₁ σ Z) ∨
      ∃ s₁ σ Z, St I X q s₁ σ Z ∧ Z ⊆ X := by
    intro q
    induction q using List.reverseRecOn with
    | nil =>
      intro r _
      refine Or.inr ⟨[], ⊥, X, ⟨rfl, ⟨[], rfl⟩, hIX, fun x hx _ ↦ hx, fun x hx _ ↦ hx, by simp,
        fun a b hab ↦ ?_, fun h ↦ ?_⟩, Subset.rfl⟩
      · obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.1 hab.symm
        exact le_nil.2 le_rfl
      · have := le_nil.1 h; omega
    | append_singleton q P ih =>
      intro r hr
      have hr' : T = q ++ P :: r := by rw [hr]; simp
      rcases ih (P :: r) hr' with h | ⟨s₁, σ, Z, h, hZX⟩
      · exact Or.inl h
      by_cases hX : Small (P.G \ X)
      · exact Or.inr (h.step hS hin hT hr' hI hI1 hX hZX)
      · have hsuf : ∀ Q ∈ P :: r, Q ∈ p₃ := by
          rcases prefix_total hTdef hr' with ⟨s, -, h4⟩ | ⟨s, h4, h5⟩
          · intro Q hQ; rw [h4]; exact List.mem_append_right _ hQ
          · cases s with
            | nil => intro Q hQ; rw [h5] at hQ; simpa using hQ
            | cons R s =>
              simp only [List.cons_append, List.cons.injEq] at h5
              obtain ⟨rfl, -⟩ := h5
              exfalso
              have hP : P ∈ p₁ ++ p₂ := by rw [h4]; simp
              rcases List.mem_append.1 hP with hP | hP
              · exact hX (k1.mono fun x hx ↦ ⟨sub_car hP hx.1, fun h ↦ hx.2 (hIX h)⟩)
              · exact hX (k3.mono fun x hx ↦ ⟨sub_car hP hx.1, hx.2⟩)
        obtain ⟨Z', hZ'⟩ := h.last hT hr' hIX hX fun Q hQ ↦ leS_piece h3 k4 (hsuf Q hQ)
        exact Or.inl ⟨s₁, σ, Z', hZ'⟩
  rcases key T [] (by simp) with ⟨s₁, σ, Z, h⟩ | ⟨s₁, σ, Z, h, -⟩ <;>
  exact h.finish hS hin hT

end CyclicFlats
