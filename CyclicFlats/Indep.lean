import CyclicFlats.Bases
import CyclicFlats.Recursion

/-!
# Independent sets

A set is independent if it contains no circuit. The main result is `exists_base_between`: for an
independent `I ⊆ X` there is a base `B ⊇ I` and a tight level `s` of `B` such that `B ⊆ X` below
`s` and `X ⊆ B` above `s`. This gives the maximality axiom for infinite matroids.
-/

open Filter Set

namespace CyclicFlats

/-! ### More on chains -/

lemma low_zero {L : List (ℕ → ℤ)} (hL : ∀ g ∈ L, ∀ n, g n = 0) {M n : ℕ} {z : ℤ} :
    Low L M n z ↔ M ≤ n ∧ 0 ≤ z := by
  induction L generalizing M z with
  | nil => exact Iff.rfl
  | cons g L ih =>
    have hg := hL g List.mem_cons_self
    constructor
    · rintro ⟨m, hm, h⟩
      have := (ih fun g hg ↦ hL g (List.mem_cons_of_mem _ hg)).1 h
      rw [hg] at this
      exact ⟨hm.trans this.1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨M, le_rfl, (ih fun g hg ↦ hL g (List.mem_cons_of_mem _ hg)).2 ⟨h1, by rw [hg]; omega⟩⟩

lemma le_append_zero {L₁ L₂ : List (ℕ → ℤ)} (hL : ∀ g ∈ L₂, ∀ n, g n = 0) {z : ℤ} :
    Le (L₁ ++ L₂) z ↔ Le L₁ z := by
  refine forall_congr' fun M ↦ exists_congr fun n ↦ ?_
  rw [low_append]
  constructor
  · rintro ⟨m, z₁, h1, h2⟩
    have := (low_zero hL).1 h2
    exact h1.mono le_rfl this.1 (by omega)
  · intro h
    exact ⟨n, z, h, (low_zero hL).2 ⟨le_rfl, by omega⟩⟩

lemma not_le_concat {L : List (ℕ → ℤ)} {g : ℕ → ℤ}
    (h : ∀ᶠ n in atTop, (bound L n : ℤ) + 1 ≤ g n) : ¬ Le (L ++ [g]) 0 := by
  intro hle
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  obtain ⟨n, hn⟩ := hle M
  obtain ⟨m, -, h1⟩ := low_concat.1 hn
  have h2 := h1.bound_le
  have h3 := hM m h1.le
  omega

/-- The sum of the absolute values at one index. -/
def absSum (L : List (ℕ → ℤ)) (n : ℕ) : ℕ := (L.map fun g ↦ (g n).natAbs).sum

lemma low_diag (L : List (ℕ → ℤ)) (n : ℕ) {z : ℤ} (h : (absSum L n : ℤ) ≤ z) : Low L n n z := by
  induction L generalizing z with
  | nil => exact ⟨le_rfl, by simpa [absSum] using h⟩
  | cons g L ih =>
    refine ⟨n, le_rfl, ih ?_⟩
    simp only [absSum, List.map_cons, List.sum_cons, Nat.cast_add] at h ⊢
    omega

lemma le_deep {L₁ L₂ : List (ℕ → ℤ)} {g : ℕ → ℤ} (h₁ : Le L₁ 0)
    (h : ∀ᶠ n in atTop, g n ≤ -((n + absSum L₂ n : ℕ) : ℤ)) (z : ℤ) : Le (L₁ ++ g :: L₂) z := by
  intro M
  obtain ⟨n₀, h0⟩ := h₁ M
  obtain ⟨N₀, hN⟩ := eventually_atTop.1 h
  set m := max (max n₀ N₀) z.natAbs with hm
  have h1 := hN m (by omega)
  refine ⟨m, low_append.2 ⟨n₀, 0, h0, m, by omega, low_diag L₂ m ?_⟩⟩
  push_cast at h1
  omega

lemma absSum_prefix {L₁ L₂ : List (ℕ → ℤ)} (n : ℕ) : absSum L₁ n ≤ absSum (L₁ ++ L₂) n := by
  simp [absSum]

lemma sub_runMax {g : ℕ → ℤ} (hg : Sub fun n ↦ (g n).natAbs) : Sub (runMax g) := by
  intro k
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hg k)
  filter_upwards [sub_const (runMax g M) k, eventually_ge_atTop M] with n h1 h2
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [mul_comm, ← Nat.le_div_iff_mul_le hk]
  refine Finset.sup_le fun m hm ↦ ?_
  rw [Nat.le_div_iff_mul_le hk, mul_comm]
  by_cases hmM : M ≤ m
  · exact (hM m hmM).trans (c_mono (by have := Finset.mem_range.1 hm; omega))
  · exact (Nat.mul_le_mul_left k (natAbs_le_runMax g (by omega))).trans h1

lemma sub_bound {L : List (ℕ → ℤ)} (hL : ∀ g ∈ L, Sub fun n ↦ (g n).natAbs) : Sub (bound L) := by
  induction L with
  | nil => exact (sub_const 0).mono fun n ↦ by simp [bound]
  | cons g L ih =>
    refine ((sub_runMax (hL g List.mem_cons_self)).add
      (ih fun g hg ↦ hL g (List.mem_cons_of_mem _ hg))).mono fun n ↦ ?_
    simp [bound]

lemma sub_absSum {L : List (ℕ → ℤ)} (hL : ∀ g ∈ L, Sub fun n ↦ (g n).natAbs) :
    Sub (absSum L) := by
  induction L with
  | nil => exact (sub_const 0).mono fun n ↦ by simp [absSum]
  | cons g L ih =>
    refine ((hL g List.mem_cons_self).add
      (ih fun g hg ↦ hL g (List.mem_cons_of_mem _ hg))).mono fun n ↦ ?_
    simp [absSum]

/-! ### Changing a set on one piece -/

lemma sub_val {p : List Piece} {B : Set Pt} (h : ∀ P ∈ p, FitP P B) :
    ∀ g ∈ val p B, Sub fun n ↦ (g n).natAbs := by
  intro g hg
  obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hg
  exact sub_size (h P hP).small1 (h P hP).small2

/-- Replace the part of `Z` on the interval of `P` by `W`. -/
def rep (P : Piece) (Z W : Set Pt) : Set Pt := (Z \ int P.a P.b) ∪ W

lemma mem_rep_of_notMem {P : Piece} {Z W : Set Pt} (hW : W ⊆ int P.a P.b) {x : Pt}
    (hx : x ∉ int P.a P.b) : x ∈ rep P Z W ↔ x ∈ Z :=
  ⟨fun h ↦ h.elim (fun h ↦ h.1) fun h ↦ absurd (hW h) hx, fun h ↦ Or.inl ⟨h, hx⟩⟩

lemma mem_rep_of_mem {P : Piece} {Z W : Set Pt} {x : Pt} (hx : x ∈ int P.a P.b) :
    x ∈ rep P Z W ↔ x ∈ W :=
  ⟨fun h ↦ h.elim (fun h ↦ absurd hx h.2) id, Or.inr⟩

lemma cut_rep {P : Piece} {Z W : Set Pt} (hW : W ⊆ int P.a P.b) : cut P (rep P Z W) = W := by
  ext x
  exact ⟨fun h ↦ (mem_rep_of_mem h.2).1 h.1, fun h ↦ ⟨Or.inr h, hW h⟩⟩

lemma cut_sub (P : Piece) (Z : Set Pt) : cut P Z ⊆ int P.a P.b := inter_subset_right

lemma mem_cut {P : Piece} {Z : Set Pt} {x : Pt} (hx : x ∈ int P.a P.b) : x ∈ cut P Z ↔ x ∈ Z :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩

lemma notMem_int_left {P : Piece} {u : L} {p : List Piece} (_ : Path p u P.a) {x : Pt}
    (hx : x ∈ int u P.a) : x ∉ int P.a P.b := fun h' ↦
  absurd (mem_int'.1 hx).2 (not_lt.2 (mem_int'.1 h').1)

lemma notMem_int_right {P : Piece} {w : L} {p : List Piece} (_ : Path p P.b w) {x : Pt}
    (hx : x ∈ int P.b w) : x ∉ int P.a P.b := fun h' ↦
  absurd (mem_int'.1 h').2 (not_lt.2 (mem_int'.1 hx).1)

lemma val_rep {p q : List Piece} {P : Piece} {u w : L} (hp : Path p u P.a) (hq : Path q P.b w)
    {Z W : Set Pt} (hW : W ⊆ int P.a P.b) :
    val (p ++ P :: q) (rep P Z W) = val p Z ++ (fun n ↦ size P.G n W) :: val q Z := by
  rw [val_append]
  congr 1
  · exact val_congr hp fun x hx ↦ mem_rep_of_notMem hW (notMem_int_left hp hx)
  · change (fun n ↦ size P.G n (cut P (rep P Z W))) :: val q (rep P Z W) = _
    rw [cut_rep hW, val_congr hq fun x hx ↦ mem_rep_of_notMem hW (notMem_int_right hq hx)]

lemma fit_of {P : Piece} {Z W : Set Pt} (h1 : Small (W \ P.G)) (h2 : Small (P.G \ W)) :
    FitP P (rep P Z W) := by
  constructor
  · exact h1.mono fun x hx ↦ ⟨(mem_rep_of_mem hx.2).1 hx.1.1, hx.1.2⟩
  · exact h2.mono fun x hx ↦ ⟨hx.1.1, fun h ↦ hx.1.2 (Or.inr h)⟩

lemma fit_rep {p q : List Piece} {P : Piece} {u w : L} (hp : Path p u P.a) (hq : Path q P.b w)
    {Z W : Set Pt} (hW : W ⊆ int P.a P.b) (hZp : ∀ Q ∈ p, FitP Q Z) (hZq : ∀ Q ∈ q, FitP Q Z)
    (h1 : Small (W \ P.G)) (h2 : Small (P.G \ W)) : ∀ Q ∈ p ++ P :: q, FitP Q (rep P Z W) := by
  intro Q hQ
  rcases List.mem_append.1 hQ with hQ | hQ
  · exact (hZp Q hQ).congr fun x hx ↦ (mem_rep_of_notMem hW (notMem_int_left hp
      (int_mono (hp.mem_le hQ).1 (hp.mem_le hQ).2 hx))).symm
  rcases List.mem_cons.1 hQ with rfl | hQ
  · exact fit_of h1 h2
  · exact (hZq Q hQ).congr fun x hx ↦ (mem_rep_of_notMem hW (notMem_int_right hq
      (int_mono (hq.mem_le hQ).1 (hq.mem_le hQ).2 hx))).symm

lemma rep_cut (P : Piece) (Z : Set Pt) : rep P Z (cut P Z) = Z := by
  ext x
  by_cases hx : x ∈ int P.a P.b
  · rw [mem_rep_of_mem hx, mem_cut hx]
  · exact mem_rep_of_notMem (cut_sub P Z) hx

/-- Interpolation on one piece. -/
lemma interp {p q : List Piece} {P : Piece} {u w : L} (hp : Path p u P.a) (hq : Path q P.b w)
    {Z I₀ Y₀ : Set Pt} (hIY : I₀ ⊆ Y₀) (hY : Y₀ ⊆ int P.a P.b) (h1 : Small (P.G \ I₀))
    (h2 : Small (Y₀ \ P.G)) (hle : ∀ a b, p = a ++ b → V a Z 0)
    (hI : V (p ++ P :: q) (rep P Z I₀) 0) (hYV : ¬ V (p ++ P :: q) (rep P Z Y₀) (-1)) :
    ∃ B₀, I₀ ⊆ B₀ ∧ B₀ ⊆ Y₀ ∧ V (p ++ P :: q) (rep P Z B₀) 0 ∧
      ¬ V (p ++ P :: q) (rep P Z B₀) (-1) := by
  have key : ∀ W, W ⊆ Y₀ → ∀ z, V (p ++ P :: q) (rep P Z W) z ↔
      LeAt (val p Z) (val q Z) (size P.G) W z := fun W hW z ↦ by
    unfold V LeAt
    rw [val_rep hp hq (hW.trans hY)]
  rw [key _ hIY] at hI
  rw [key _ Subset.rfl] at hYV
  obtain ⟨B₀, b1, b2, b3, b4⟩ := interpolation (L₁ := val p Z) (L₃ := val q Z) hIY (sizeOn h1 h2)
    (fun H hH ↦ by
      obtain ⟨t, ht⟩ := hH
      obtain ⟨a, b, rfl, rfl, -⟩ := List.append_eq_map_iff.1 ht
      exact ⟨0, hle a b rfl⟩) hI hYV
  exact ⟨B₀, b1, b2, (key _ b2 _).2 b3, fun h ↦ b4 ((key _ b2 _).1 h)⟩

/-! ### Dependent sets -/

variable {S : Set Piece}

/-- A set is independent if it contains no circuit. -/
def Ind (S : Set Piece) (I : Set Pt) : Prop := ∀ C ∈ Circ S, ¬ C ⊆ I

lemma prefix_cases {T p r a b : List Piece} {P : Piece} (h : T = p ++ P :: r) (h' : T = a ++ b) :
    (∃ s, p = a ++ s) ∨ ∃ s, a = p ++ P :: s ∧ r = s ++ b := by
  rcases prefix_total h h' with ⟨s, h1, h2⟩ | ⟨s, h1, -⟩
  · cases s with
    | nil => exact Or.inl ⟨[], by simpa using h1.symm⟩
    | cons Q s =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact Or.inr ⟨s, h1, rfl⟩
  · exact Or.inl ⟨s, h1⟩

lemma small_int_not {P : Piece} (hP : Good P) {W : Set Pt} (h : Small (P.G \ W)) : ¬ Small W := by
  intro hW
  refine hP.right P.a le_rfl P.lt ((hW.union h).mono fun x hx ↦ ?_)
  by_cases hxW : x ∈ W
  exacts [Or.inl hxW, Or.inr ⟨hx.1, hxW⟩]

/-- If the first excess of `Z` occurs at the end of `P`, then `Z` contains a circuit. -/
lemma circ_of_first_excess (hS : Final S) {p r : List Piece} {P : Piece} (hin : In S (p ++ P :: r))
    (hT : Path (p ++ P :: r) ⊥ ⊤) {Z : Set Pt} (hZ : ∀ Q ∈ p, FitP Q Z) (hZP : FitP P Z)
    (hle : ∀ a b, p = a ++ b → V a Z 0) (hex : ¬ V (p ++ [P]) Z 0) : ∃ C ∈ Circ S, C ⊆ Z := by
  obtain ⟨v, hp, hv, hr⟩ := path_append.1 hT
  rw [← hv] at hp
  have hgood : Good P := hS.good P (hin P (by simp))
  -- a very deficient subset on `P`
  obtain ⟨Z', z1, z2, z3, z4, z5⟩ := exists_deep (empty_subset (cut P Z)) hZP.small1 hZP.small2
    (by rw [sdiff_empty]; exact small_int_not hgood hZP.small2) sub_id
  have hq0 : Path ([] : List Piece) P.b P.b := rfl
  have hlow : V (p ++ [P]) (rep P Z Z') 0 := by
    unfold V
    rw [val_rep hp hq0 (z2.trans (cut_sub P Z))]
    exact le_deep (hle p [] (by simp)) (z5.mono fun n hn ↦ by simpa [absSum, val] using hn) 0
  obtain ⟨B₀, b1, b2, b3, b4⟩ := interp hp hq0 z2 (cut_sub P Z) z4 hZP.small1 hle hlow
    (by rw [rep_cut]; exact fun h ↦ hex (h.mono_z (by omega)))
  have hB₀ : B₀ ⊆ int P.a P.b := b2.trans (cut_sub P Z)
  -- the base
  set B : Set Pt := (Z ∩ F P.a) ∪ B₀ ∪ car r with hB
  have hBlow : ∀ x ∈ int ⊥ P.b, x ∈ B ↔ x ∈ rep P Z B₀ := by
    intro x hx
    rw [mem_int'] at hx
    have hxr : x ∉ car r := fun h ↦ absurd hx.2 (not_lt.2 (mem_int'.1 (hr.car_sub h)).1)
    by_cases hxP : x ∈ int P.a P.b
    · rw [mem_rep_of_mem hxP]
      refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (Or.inr h)⟩
      rcases h with (h | h) | h
      exacts [absurd h.2 hxP.2, h, absurd h hxr]
    · rw [mem_rep_of_notMem hB₀ hxP]
      have hxa : x ∈ F P.a := by
        by_contra h
        exact hxP ⟨hx.2, h⟩
      refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (Or.inl ⟨h, hxa⟩)⟩
      rcases h with (h | h) | h
      exacts [h.1, absurd (hB₀ h) hxP, absurd h hxr]
  have hBhigh : ∀ x ∈ int P.b ⊤, x ∈ B ↔ x ∈ car r := by
    intro x hx
    rw [mem_int'] at hx
    refine ⟨fun h ↦ ?_, Or.inr⟩
    rcases h with (h | h) | h
    · exact absurd ((mem_F.1 h.2).trans P.lt) (not_lt.2 hx.1)
    · exact absurd (mem_int'.1 (hB₀ h)).2 (not_lt.2 hx.1)
    · exact h
  have hpP : Path (p ++ [P]) ⊥ P.b := path_append.2 ⟨P.a, hp, path_single P⟩
  have hBsmall1 : Small (B₀ \ P.G) := hZP.small1.mono (sdiff_subset_sdiff_left b2)
  have hBsmall2 : Small (P.G \ B₀) := z4.mono (sdiff_subset_sdiff_right b1)
  have hfit1 := fit_rep hp hq0 (Z := Z) hB₀ hZ (by simp) hBsmall1 hBsmall2
  have hTeq : p ++ P :: r = (p ++ [P]) ++ r := by simp
  have hcarr : ∀ Q ∈ r, cut Q (car r) = Q.G := by
    intro Q hQ
    obtain ⟨r₁, r₂, rfl, c1, c2⟩ := hr.split_mem hQ
    ext x
    exact ⟨fun h ↦ mem_piece c1 c2 h.2 h.1, fun h ↦ ⟨sub_car hQ h, Q.sub h⟩⟩
  have hzero : ∀ s t, r = s ++ t → ∀ g ∈ val s B, ∀ n, g n = 0 := by
    rintro s t rfl g hg n
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hg
    have hQr : Q ∈ s ++ t := by simp [hQ]
    have : cut Q B = Q.G := by
      rw [← hcarr Q hQr]
      ext x
      exact and_congr_left fun hx ↦
        hBhigh x (int_mono (hr.mem_le hQr).1 (hr.mem_le hQr).2 hx)
    simp only [this, size_self]
  have hval : val (p ++ [P]) B = val (p ++ [P]) (rep P Z B₀) := val_congr hpP hBlow
  have hbase : Base S (p ++ P :: r) B := by
    refine ⟨hin, hT, fun Q hQ ↦ ?_, fun a b hab ↦ ?_, fun h ↦ b4 ?_⟩
    · rw [hTeq] at hQ
      rcases List.mem_append.1 hQ with hQ | hQ
      · exact (hfit1 Q hQ).congr fun x hx ↦
          (hBlow x (int_mono (hpP.mem_le hQ).1 (hpP.mem_le hQ).2 hx)).symm
      · have h1 := hcarr Q hQ
        have h2 : ∀ x ∈ int Q.a Q.b, x ∈ B ↔ x ∈ Q.G := fun x hx ↦ by
          rw [hBhigh x (int_mono (hr.mem_le hQ).1 (hr.mem_le hQ).2 hx), ← h1]
          exact (mem_cut hx).symm
        exact ⟨small_empty.mono fun x hx ↦ hx.1.2 ((h2 x hx.2).1 hx.1.1),
          small_empty.mono fun x hx ↦ hx.1.2 ((h2 x hx.2).2 hx.1.1)⟩
    · rcases prefix_cases rfl hab with ⟨s, rfl⟩ | ⟨s, rfl, h1⟩
      · obtain ⟨m, h2, h3⟩ := path_append.1 hp
        unfold V
        rw [val_congr h2 (B' := Z) fun x hx ↦ ?_]
        · exact hle a s rfl
        · have hxP : x ∈ int ⊥ P.a := int_mono le_rfl h3.le hx
          rw [hBlow x (int_mono le_rfl P.lt.le hxP)]
          exact mem_rep_of_notMem hB₀ (notMem_int_left hp hxP)
      · unfold V
        rw [show p ++ P :: s = (p ++ [P]) ++ s by simp, val_append,
          le_append_zero (hzero s b h1), hval]
        exact b3
    · unfold V at h
      rw [hTeq, val_append, le_append_zero (hzero r [] (by simp)), hval] at h
      exact h
  -- a point of `Z` outside the base
  have hne : ∃ e ∈ cut P Z, e ∉ B₀ := by
    by_contra hcon
    push Not at hcon
    have : cut P Z = B₀ := Subset.antisymm hcon b2
    rw [← this, rep_cut] at b3
    exact hex b3
  obtain ⟨e, he1, he2⟩ := hne
  have heP : e ∈ int P.a P.b := he1.2
  have heB : e ∉ B := fun h ↦ he2 (by
    have := (hBlow e (int_mono bot_le le_rfl heP)).1 h
    exact (mem_rep_of_mem heP).1 this)
  refine ⟨insert e (B ∩ F P.b), ⟨_, B, e, p ++ [P], r, P.b, hbase, heB,
    ⟨hTeq, hpP, heP.1, ?_, ?_⟩, rfl⟩, ?_⟩
  · unfold V; rw [hval]; exact b4
  · intro a b c' hab ha hec hc'
    exfalso
    rcases prefix_cases rfl hab with ⟨s, rfl⟩ | ⟨s, rfl, -⟩
    · obtain ⟨m, h2, h3⟩ := path_append.1 hp
      obtain rfl := h2.end_eq ha
      exact heP.2 (F_mono h3.le hec)
    · obtain ⟨m, h2, h3, h4⟩ := path_append.1 ha
      exact absurd h4.le (not_le.2 hc')
  · rintro x (rfl | ⟨hx, hxb⟩)
    · exact he1.1
    · rcases hx with (hx | hx) | hx
      · exact hx.1
      · exact (b2 hx).1
      · exact absurd (mem_F.1 hxb) (not_lt.2 (mem_int'.1 (hr.car_sub hx)).1)

/-- An independent set that fits an initial segment of a tiling has value at most `0` there. -/
lemma Ind.le (hS : Final S) {T : List Piece} (hin : In S T) (hT : Path T ⊥ ⊤) {Z : Set Pt}
    (hZ : Ind S Z) : ∀ (p r : List Piece), T = p ++ r → (∀ Q ∈ p, FitP Q Z) → V p Z 0 := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro r _ _; exact le_nil.2 le_rfl
  | append_singleton p P ih =>
    intro r hr hfit
    by_contra hcon
    have hr' : T = p ++ P :: r := by rw [hr]; simp
    have hle : ∀ a b, p = a ++ b → V a Z 0 := by
      rintro a b rfl
      -- all initial segments, by the same induction
      have : ∀ (n : ℕ) (a b : List Piece), a.length ≤ n → T = a ++ b → (∀ Q ∈ a, FitP Q Z) →
          V a Z 0 := by
        intro n
        induction n with
        | zero =>
          intro a b hn _ _
          have : a = [] := List.length_eq_zero_iff.1 (by omega)
          subst this; exact le_nil.2 le_rfl
        | succ n ihn =>
          intro a b hn hab hfa
          rcases List.eq_nil_or_concat a with rfl | ⟨a₀, Q, rfl⟩
          · exact le_nil.2 le_rfl
          rw [List.concat_eq_append] at hn hab hfa ⊢
          by_contra hcon'
          have hab' : T = a₀ ++ Q :: b := by rw [hab]; simp
          simp only [List.length_append, List.length_cons, List.length_nil] at hn
          obtain ⟨C, hC, hCZ⟩ := circ_of_first_excess hS (hab' ▸ hin) (hab' ▸ hT)
            (fun R hR ↦ hfa R (by simp [hR])) (hfa Q (by simp)) (fun s t hst ↦
              ihn s (t ++ Q :: b) (by rw [hst] at hn; simp at hn; omega)
                (by rw [hab', hst]; simp) fun R hR ↦ hfa R (by simp [hst, hR])) hcon'
          exact hZ C hC hCZ
      exact this a.length a (b ++ P :: r) le_rfl (by rw [hr']; simp)
        fun Q hQ ↦ hfit Q (by simp [hQ])
    obtain ⟨C, hC, hCZ⟩ := circ_of_first_excess hS (hr' ▸ hin) (hr' ▸ hT)
      (fun Q hQ ↦ hfit Q (by simp [hQ])) (hfit P (by simp)) hle hcon
    exact hZ C hC hCZ

lemma exists_switch {α : Type*} (Q : List α → Prop) (l : List α) (h0 : ¬ Q []) (h1 : Q l) :
    ∃ b₁ P b₂, l = b₁ ++ P :: b₂ ∧ ¬ Q b₁ ∧ Q (b₁ ++ [P]) := by
  induction l using List.reverseRecOn with
  | nil => exact absurd h1 h0
  | append_singleton l P ih =>
    by_cases h : Q l
    · obtain ⟨b₁, R, b₂, rfl, h2, h3⟩ := ih h
      exact ⟨b₁, R, b₂ ++ [P], by simp, h2, h3⟩
    · exact ⟨l, P, [], rfl, h, h1⟩

/-- Interpolation on several pieces. -/
lemma interp_multi {a : List Piece} {v : L} (ha : Path a ⊥ v) {W₀ U : Set Pt} (hWU : W₀ ⊆ U)
    (hW : ∀ Q ∈ a, FitP Q W₀) (hU : ∀ Q ∈ a, FitP Q U)
    (hle : ∀ s t, a = s ++ t → t ≠ [] → V s U 0) (h0 : V a W₀ 0) (h1 : ¬ V a U 0) :
    ∃ W, W₀ ⊆ W ∧ W ⊆ U ∧ (∀ Q ∈ a, FitP Q W) ∧ V a W 0 ∧ ¬ V a W (-1) := by
  classical
  -- `W₀` on the pieces of `b`, and `U` elsewhere
  let H : List Piece → Set Pt := fun b ↦ {x | x ∈ U ∧ ((∃ Q ∈ b, x ∈ int Q.a Q.b) → x ∈ W₀)}
  have hHU : ∀ b, H b ⊆ U := fun b x hx ↦ hx.1
  have hWH : ∀ b, W₀ ⊆ H b := fun b x hx ↦ ⟨hWU hx, fun _ ↦ hx⟩
  have hH0 : ¬ V a (H []) 0 := by
    have : H [] = U := by ext x; simp [H]
    rwa [this]
  have hHa : V a (H a) 0 := by
    unfold V
    rw [val_congr ha (B := H a) (B' := W₀) fun x hx ↦ ⟨fun h ↦ h.2 ?_, fun h ↦ hWH a h⟩]
    · exact h0
    · rw [mem_int'] at hx
      obtain ⟨s, Q, t, rfl, -, -, h2, h3⟩ := ha.exists_piece hx.1 hx.2
      exact ⟨Q, by simp, mem_int'.2 ⟨h2, h3⟩⟩
  obtain ⟨b₁, P, b₂, rfl, hs1, hs2⟩ := exists_switch (fun b ↦ V a (H b) 0) a hH0 hHa
  obtain ⟨m, hb1, hm, hb2⟩ := path_append.1 ha
  rw [← hm] at hb1
  have hfitH : ∀ b, ∀ Q ∈ b₁ ++ P :: b₂, FitP Q (H b) := fun b Q hQ ↦
    ⟨(hU Q hQ).1.weaken le_rfl le_rfl (fun x _ hx ↦ hHU b hx) fun x _ ↦ id,
      (hW Q hQ).2.weaken le_rfl le_rfl (fun x _ ↦ id) fun x _ hx ↦ hWH b hx⟩
  -- the two hybrid sets differ only on `P`
  have hHP : ∀ x ∈ int P.a P.b, x ∈ H b₁ ↔ x ∈ U := by
    refine fun x hx ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    rintro ⟨Q, hQ, hxQ⟩
    exact absurd hx (notMem_int_left hb1 (int_mono (hb1.mem_le hQ).1 (hb1.mem_le hQ).2 hxQ))
  have hr2 : ∀ x ∈ int ⊥ v, x ∈ H (b₁ ++ [P]) ↔ x ∈ rep P (H b₁) (cut P W₀) := by
    intro x _
    by_cases hxP : x ∈ int P.a P.b
    · rw [mem_rep_of_mem hxP, mem_cut hxP]
      exact ⟨fun h ↦ h.2 ⟨P, by simp, hxP⟩, fun h ↦ hWH _ h⟩
    · rw [mem_rep_of_notMem (cut_sub P W₀) hxP]
      refine and_congr_right fun _ ↦ imp_congr_left ⟨?_, ?_⟩
      · rintro ⟨Q, hQ, hxQ⟩
        rcases List.mem_append.1 hQ with hQ | hQ
        · exact ⟨Q, hQ, hxQ⟩
        · rw [List.mem_singleton.1 hQ] at hxQ; exact absurd hxQ hxP
      · rintro ⟨Q, hQ, hxQ⟩; exact ⟨Q, by simp [hQ], hxQ⟩
  have hle' : ∀ s t, b₁ = s ++ t → V s (H b₁) 0 := by
    rintro s t rfl
    refine (hle s (t ++ P :: b₂) (by simp) (by simp)).mono_set (fun Q _ ↦
      inter_subset_inter_left _ (hHU _)) (fun Q hQ ↦ hU Q (by simp [hQ]))
      fun Q hQ ↦ hfitH _ Q (by simp [hQ])
  have hPm : P ∈ b₁ ++ P :: b₂ := by simp
  obtain ⟨B₀, c1, c2, c3, c4⟩ := interp hb1 hb2 (Z := H b₁) (I₀ := cut P W₀) (Y₀ := cut P (H b₁))
    (inter_subset_inter_left _ (hWH b₁)) (cut_sub _ _) (hW P hPm).small2 (hfitH b₁ P hPm).small1
    hle' (by unfold V; rw [← val_congr ha hr2]; exact hs2)
    (by rw [rep_cut]; exact fun h ↦ hs1 (h.mono_z (by omega)))
  have hB₀ : B₀ ⊆ int P.a P.b := c2.trans (cut_sub _ _)
  refine ⟨rep P (H b₁) B₀, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_, c3, c4⟩
  · by_cases hxP : x ∈ int P.a P.b
    · exact Or.inr (c1 ⟨hx, hxP⟩)
    · exact Or.inl ⟨hWH _ hx, hxP⟩
  · rcases hx with hx | hx
    · exact hx.1.1
    · exact (c2 hx).1.1
  · exact fit_rep hb1 hb2 hB₀ (fun Q hQ ↦ hfitH _ Q (by simp [hQ]))
      (fun Q hQ ↦ hfitH _ Q (by simp [hQ])) ((hfitH b₁ P hPm).small1.mono
        (sdiff_subset_sdiff_left c2)) ((hW P hPm).small2.mono (sdiff_subset_sdiff_right c1))

/-- There is a base `B ⊇ I` with a tight level `s` such that `B ⊆ X` below `s` and `X ⊆ B`
above `s`. -/
def BaseBetween (S : Set Piece) (I X : Set Pt) : Prop :=
  ∃ T B p r s, Base S T B ∧ T = p ++ r ∧ Path p ⊥ s ∧ ¬ V p B (-1) ∧ I ⊆ B ∧
    (∀ x ∈ B, x ∈ F s → x ∈ X) ∧ ∀ x ∈ X, x ∉ F s → x ∈ B

lemma Ind.mono {I J : Set Pt} (hJ : Ind S J) (h : I ⊆ J) : Ind S I :=
  fun C hC hCI ↦ hJ C hC (hCI.trans h)

end CyclicFlats
