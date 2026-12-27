import CyclicFlats.Systems

/-!
# The extension step

For a system `S` and sets `I ⊆ X` there is a tiling, with finitely many new pieces, that is
contained in `I` up to a level `t₁`, lies between `I` and `X` from `t₁` to `t₂`, and contains `X`
from `t₂` on, all up to small sets.
-/

open Filter Set

namespace CyclicFlats

variable {S : Set Piece}

lemma NG_sub : S ∪ NG S ⊆ S ∪ {P | New S P} := union_subset_union_right _ fun _ h ↦ h.1

/-- `t` is reached by a path of old and new pieces inside `Y`. -/
def Reach (S : Set Piece) (Y : Set Pt) (t : L) : Prop :=
  ∃ p, In (S ∪ NG S) p ∧ Path p ⊥ t ∧ Small (car p \ Y)

lemma Reach.snoc {Y : Set Pt} {P : Piece} (h : Reach S Y P.a) (hP : P ∈ S ∪ NG S)
    (hs : Small (P.G \ Y)) : Reach S Y P.b := by
  obtain ⟨p, h1, h2, h3⟩ := h
  refine ⟨p ++ [P], in_append.2 ⟨h1, in_cons.2 ⟨hP, in_nil⟩⟩,
    path_append.2 ⟨P.a, h2, path_single P⟩, (h3.union hs).mono ?_⟩
  rw [car_append, car_cons, car_nil, union_empty, union_sdiff_distrib]

lemma piece_small {X Y : Set Pt} {P : Piece} {u v : L} (h : LeS X Y u v) (h1 : u ≤ P.a)
    (h2 : P.b ≤ v) (hX : P.G ⊆ X) : Small (P.G \ Y) :=
  Small.mono h fun _ hx ↦ ⟨⟨hX hx.1, hx.2⟩, int_mono h1 h2 (P.sub hx.1)⟩

lemma Sys.reach_step (hS : Sys S) {Y : Set Pt} : ∀ (n : ℕ) (p' : List Piece) (t w' c : L),
    p'.length ≤ n → Reach S Y t → In S p' → Path p' w' c → w' ≤ t → t < c →
    LeS (car p') Y t c → Reach S Y c := by
  intro n
  induction n with
  | zero =>
    intro p' t w' c hn _ _ h h1 h2 _
    have : p' = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    exact absurd (show w' = c from h) (h1.trans_lt h2).ne
  | succ n ih =>
    intro p' t w' c hn ht hp' h' h1 h2 h3
    by_cases hex : ∃ p d w, In S p ∧ Path p d w ∧ t ≤ d ∧ d < c ∧ c ≤ w ∧ LeS Y (car p) d c
    · obtain ⟨p, d, w, hp, h, h4, h5, h6, h7⟩ := hex
      obtain ⟨P, hP, hP'⟩ := hS.s0 p p' d c w w' hp hp' h h' (h1.trans h4) h5 h6
        ((h3.weaken h4 le_rfl (fun x _ ↦ id) fun x _ ↦ id).trans h7)
      have hdP := (h.mem_le hP).1
      obtain ⟨p₁, p₂, rfl, h8, h9⟩ := h'.split_mem hP'
      simp only [List.length_append, List.length_cons] at hn
      have hPlt := P.lt
      have hPa : Reach S Y P.a := by
        rcases (h4.trans hdP).eq_or_lt with he | he
        · exact he ▸ ht
        · exact ih p₁ t w' P.a (by omega) ht (in_append.1 hp').1 h8 h1 he
            (h3.weaken le_rfl (hPlt.le.trans h9.le)
              (fun x hx hx' ↦ (mem_car_left' h9 (mem_int'.1 hx).2).2 hx') fun x _ ↦ id)
      have hPb : Reach S Y P.b := hPa.snoc (Or.inl (hp' P hP'))
        (piece_small h3 (h4.trans hdP) h9.le (sub_car hP'))
      rcases h9.le.eq_or_lt with he | he
      · exact he ▸ hPb
      · exact ih p₂ P.b P.b c (by omega) hPb (in_cons.1 (in_append.1 hp').2).2 h9 le_rfl he
          (h3.weaken ((h4.trans hdP).trans hPlt.le) le_rfl
            (fun x hx hx' ↦ (mem_car_right' h8 (mem_int'.1 hx).1).2 hx') fun x _ ↦ id)
    · push Not at hex
      obtain ⟨P, hP, rfl, rfl, -, hPY⟩ := hS.exists_new h2 (empty_subset Y) hex
        (fun p w' c hp h h4 h5 _ hs ↦ car_not_small (fun P hP ↦ hS.good P (hp P hP)) h h4 h5
          (Small.mono hs fun x hx ↦ ⟨⟨hx.1, notMem_empty x⟩, hx.2⟩))
      exact ht.snoc (Or.inr hP) (small_empty.mono fun x hx ↦ hx.2 (hPY hx.1))

/-- There is a largest level that is reached. -/
theorem Sys.exists_reach (hS : Sys S) (Y : Set Pt) : ∃ t, Reach S Y t ∧
    ∀ p' w' c, In S p' → Path p' w' c → w' ≤ t → t < c → ¬ LeS (car p') Y t c := by
  set σ : L := sSup {t | Reach S Y t} with hσ
  have hbot : Reach S Y ⊥ := ⟨[], in_nil, rfl, small_empty.mono (by simp [car_nil])⟩
  have hmax : ∀ t, Reach S Y t → t ≤ σ := fun t ht ↦ le_sSup ht
  suffices h : Reach S Y σ from ⟨σ, h, fun p' w' c h1 h2 h3 h4 h5 ↦
    absurd (hmax c (hS.reach_step _ p' σ w' c le_rfl h h1 h2 h3 h4 h5)) (not_le.2 h4)⟩
  by_contra hcon
  have hpos : ⊥ < σ := lt_of_le_of_ne bot_le fun h ↦ hcon (h ▸ hbot)
  have key : ∀ (n : ℕ) (p : List Piece) (d w : L), p.length ≤ n → In S p → Path p d w →
      d < σ → σ ≤ w → ¬ LeS Y (car p) d σ := by
    intro n
    induction n with
    | zero =>
      intro p d w hn _ h h1 h2 _
      have : p = [] := List.length_eq_zero_iff.1 (by omega)
      subst this
      exact absurd (show d = w from h) (h1.trans_le h2).ne
    | succ n ih =>
      intro p d w hn hp h h1 h2 h3
      obtain ⟨t, ht, hdt⟩ := lt_sSup_iff.1 h1
      have htσ : t < σ := lt_of_le_of_ne (hmax t ht) fun h ↦ hcon (h ▸ ht)
      obtain ⟨q, hq, hq1, hq2⟩ := ht
      obtain ⟨P, hP, hP'⟩ := hS.s0.mixedA _ p q d t w ⊥ le_rfl hp (hq.mono NG_sub) h hq1 bot_le hdt
        (htσ.le.trans h2) ((LeS.of_small hq2).trans
          (h3.weaken le_rfl htσ.le (fun x _ ↦ id) fun x _ ↦ id))
      have hPt := (hq1.mem_le hP').2
      obtain ⟨p₁, p₂, rfl, h8, h9⟩ := h.split_mem hP
      simp only [List.length_append, List.length_cons] at hn
      exact ih p₂ P.b w (by omega) (in_cons.1 (in_append.1 hp).2).2 h9 (hPt.trans_lt htσ) h2
        (h3.weaken (h8.le.trans P.lt.le) le_rfl (fun x _ ↦ id)
          fun x hx hx' ↦ (mem_car_right' h8 (mem_int'.1 hx).1).1 hx')
  obtain ⟨P, hP, ha, hb, -, hPY⟩ := hS.exists_new hpos (empty_subset Y)
    (fun p d w hp h _ h1 h2 ↦ key _ p d w le_rfl hp h h1 h2)
    (fun p w' c hp h h4 h5 _ hs ↦ car_not_small (fun P hP ↦ hS.good P (hp P hP)) h h4 h5
      (Small.mono hs fun x hx ↦ ⟨⟨hx.1, notMem_empty x⟩, hx.2⟩))
  exact hcon (hb ▸ Reach.snoc (ha ▸ hbot) (Or.inr hP)
    (small_empty.mono fun x hx ↦ hx.2 (hPY hx.1)))

/-- From `t` on there is a path of old and new pieces that contains `Y`. -/
def CoReach (S : Set Piece) (Y : Set Pt) (t : L) : Prop :=
  ∃ p, In (S ∪ NG S) p ∧ Path p t ⊤ ∧ LeS Y (car p) t ⊤

lemma CoReach.cons {Y : Set Pt} {P : Piece} (h : CoReach S Y P.b) (hP : P ∈ S ∪ NG S)
    (hs : LeS Y P.G P.a P.b) : CoReach S Y P.a := by
  obtain ⟨p, h1, h2, h3⟩ := h
  refine ⟨P :: p, in_cons.2 ⟨hP, h1⟩, ⟨rfl, h2⟩, (Small.union h3 hs).mono ?_⟩
  rintro x ⟨⟨hxY, hxp⟩, hxi⟩
  rw [car_cons, mem_union, not_or] at hxp
  rw [mem_int'] at hxi
  by_cases hx : ps x < P.b
  · exact Or.inr ⟨⟨hxY, hxp.1⟩, mem_int'.2 ⟨hxi.1, hx⟩⟩
  · exact Or.inl ⟨⟨hxY, hxp.2⟩, mem_int'.2 ⟨not_lt.1 hx, hxi.2⟩⟩

lemma mem_piece {p₁ p₂ : List Piece} {P : Piece} {u w : L} (h1 : Path p₁ u P.a)
    (h2 : Path p₂ P.b w) {x : Pt} (hx : x ∈ int P.a P.b) (h : x ∈ car (p₁ ++ P :: p₂)) :
    x ∈ P.G := by
  rw [mem_int'] at hx
  rw [mem_car_right h1 hx.1] at h
  obtain ⟨Q, hQ, hxQ⟩ := (mem_car_left (p := [P]) h2 hx.2).1 h
  exact (List.mem_singleton.1 hQ) ▸ hxQ

lemma Sys.coreach_step (hS : Sys S) {Y : Set Pt} : ∀ (n : ℕ) (p : List Piece) (t d w : L),
    p.length ≤ n → CoReach S Y t → In S p → Path p d w → d < t → t ≤ w →
    LeS Y (car p) d t → CoReach S Y d := by
  intro n
  induction n with
  | zero =>
    intro p t d w hn _ _ h h1 h2 _
    have : p = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    exact absurd (show d = w from h) (h1.trans_le h2).ne
  | succ n ih =>
    intro p t d w hn ht hp h h1 h2 h3
    by_cases hex : ∃ p' w' c, In S p' ∧ Path p' w' c ∧ w' ≤ d ∧ d < c ∧ c ≤ t ∧ LeS (car p') Y d c
    · obtain ⟨p', w', c, hp', h', h4, h5, h6, h7⟩ := hex
      obtain ⟨P, hP, hP'⟩ := hS.s0 p p' d c w w' hp hp' h h' h4 h5 (h6.trans h2)
        (h7.trans (h3.weaken le_rfl h6 (fun x _ ↦ id) fun x _ ↦ id))
      have hPc := (h'.mem_le hP').2
      obtain ⟨p₁, p₂, rfl, h8, h9⟩ := h.split_mem hP
      simp only [List.length_append, List.length_cons] at hn
      have hPlt := P.lt
      have hPb : CoReach S Y P.b := by
        rcases (hPc.trans h6).eq_or_lt with he | he
        · exact he ▸ ht
        · exact ih p₂ t P.b w (by omega) ht (in_cons.1 (in_append.1 hp).2).2 h9 he h2
            (h3.weaken (h8.le.trans hPlt.le) le_rfl (fun x _ ↦ id)
              fun x hx hx' ↦ (mem_car_right' h8 (mem_int'.1 hx).1).1 hx')
      have hPa : CoReach S Y P.a := hPb.cons (Or.inl (hp P hP))
        (h3.weaken h8.le (hPc.trans h6) (fun x _ ↦ id) fun x hx hx' ↦ mem_piece h8 h9 hx hx')
      rcases h8.le.eq_or_lt with he | he
      · exact he ▸ hPa
      · exact ih p₁ P.a d P.a (by omega) hPa (in_append.1 hp).1 h8 he le_rfl
          (h3.weaken le_rfl (hPlt.le.trans (hPc.trans h6)) (fun x _ ↦ id)
            fun x hx hx' ↦ (mem_car_left' h9 (mem_int'.1 hx).2).1 hx')
    · push Not at hex
      obtain ⟨P, hP, rfl, rfl, hPY, -⟩ := hS.exists_new h1 (subset_univ Y)
        (fun p d w hp h _ h5 h6 hs ↦ compl_not_small (fun P hP ↦ hS.good P (hp P hP)) h h5 h6
          (Small.mono hs fun x hx ↦ ⟨⟨mem_univ x, hx.2⟩, hx.1⟩)) hex
      exact ht.cons (Or.inr hP) (small_empty.mono fun x hx ↦ hx.1.2 (hPY x hx.2 hx.1.1))

/-- There is a smallest level from which `Y` can be covered. -/
theorem Sys.exists_coreach (hS : Sys S) (Y : Set Pt) : ∃ t, CoReach S Y t ∧
    ∀ p d w, In S p → Path p d w → d < t → t ≤ w → ¬ LeS Y (car p) d t := by
  set τ : L := sInf {t | CoReach S Y t} with hτ
  have hint : int (⊤ : L) ⊤ = ∅ := by simp [int]
  have htop : CoReach S Y ⊤ := ⟨[], in_nil, rfl, small_empty.mono (by simp [hint])⟩
  have hmin : ∀ t, CoReach S Y t → τ ≤ t := fun t ht ↦ sInf_le ht
  suffices h : CoReach S Y τ from ⟨τ, h, fun p d w h1 h2 h3 h4 h5 ↦
    absurd (hmin d (hS.coreach_step _ p τ d w le_rfl h h1 h2 h3 h4 h5)) (not_le.2 h3)⟩
  by_contra hcon
  have hlt : τ < ⊤ := lt_of_le_of_ne le_top fun h ↦ hcon (h ▸ htop)
  have key : ∀ (n : ℕ) (p' : List Piece) (w' c : L), p'.length ≤ n → In S p' → Path p' w' c →
      w' ≤ τ → τ < c → ¬ LeS (car p') Y τ c := by
    intro n
    induction n with
    | zero =>
      intro p' w' c hn _ h h1 h2 _
      have : p' = [] := List.length_eq_zero_iff.1 (by omega)
      subst this
      exact absurd (show w' = c from h) (h1.trans_lt h2).ne
    | succ n ih =>
      intro p' w' c hn hp' h' h1 h2 h3
      obtain ⟨t, ht, htc⟩ := sInf_lt_iff.1 h2
      have htτ : τ < t := lt_of_le_of_ne (hmin t ht) fun h ↦ hcon (h ▸ ht)
      obtain ⟨q, hq, hq1, hq2⟩ := ht
      obtain ⟨P, hP, hP'⟩ := hS.s0.mixedB _ q p' t c ⊤ w' le_rfl (hq.mono NG_sub) hp' hq1 h'
        (h1.trans htτ.le) htc le_top ((h3.weaken htτ.le le_rfl (fun x _ ↦ id) fun x _ ↦ id).trans
          (hq2.weaken le_rfl le_top (fun x _ ↦ id) fun x _ ↦ id))
      have hPt := (hq1.mem_le hP).1
      obtain ⟨p₁, p₂, rfl, h8, h9⟩ := h'.split_mem hP'
      simp only [List.length_append, List.length_cons] at hn
      exact ih p₁ w' P.a (by omega) (in_append.1 hp').1 h8 h1 (htτ.trans_le hPt)
        (h3.weaken le_rfl (P.lt.le.trans h9.le)
          (fun x hx hx' ↦ (mem_car_left' h9 (mem_int'.1 hx).2).2 hx') fun x _ ↦ id)
  obtain ⟨P, hP, ha, hb, hPY, -⟩ := hS.exists_new hlt (subset_univ Y)
    (fun p d w hp h _ h5 h6 hs ↦ compl_not_small (fun P hP ↦ hS.good P (hp P hP)) h h5 h6
      (Small.mono hs fun x hx ↦ ⟨⟨mem_univ x, hx.2⟩, hx.1⟩))
    (fun p w' c hp h h1 h2 _ ↦ key _ p w' c le_rfl hp h h1 h2)
  refine hcon (ha ▸ CoReach.cons (hb ▸ htop) (Or.inr hP) (small_empty.mono fun x hx ↦ ?_))
  exact hx.1.2 (hPY x (ha ▸ hb ▸ hx.2) hx.1.1)

/-- Adding the pieces of a path of old and new pieces to a system gives a system. -/
lemma Sys.add_path (hS : Sys S) {q : List Piece} {a b : L} (hq : In (S ∪ NG S) q)
    (h : Path q a b) : Sys (S ∪ {P | P ∈ q}) where
  s0 := (hS.s0.extend_path (hq.mono NG_sub) h).1
  good := by
    rintro P (hP | hP)
    · exact hS.good P hP
    · exact (hq P hP).elim (hS.good P) fun h ↦ h.2
  dns := fun x y hxy ↦ by
    obtain ⟨c, p, q, h1, h2, h3, h4, h5⟩ := hS.dns x y hxy
    exact ⟨c, p, q, h1, h2, h3.mono subset_union_left, h4.mono subset_union_left, h5⟩
  card := by
    refine (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
      hS.card ?_)
    exact (Set.Finite.mk_lt_aleph0 (List.finite_toSet q)).trans Cardinal.aleph0_lt_continuum

/-- What the construction gives for a pair `I ⊆ X`: a tiling in three parts. -/
def Tiled (S : Set Piece) (I X : Set Pt) : Prop :=
  ∃ p₁ p₂ p₃ t₁ t₂, In S p₁ ∧ In S p₂ ∧ In S p₃ ∧ Path p₁ ⊥ t₁ ∧ Path p₂ t₁ t₂ ∧ Path p₃ t₂ ⊤ ∧
    Small (car p₁ \ I) ∧ LeS I (car p₂) t₁ t₂ ∧ Small (car p₂ \ X) ∧ LeS X (car p₃) t₂ ⊤

/-- **The extension step.** -/
theorem Sys.extend (hS : Sys S) {I X : Set Pt} (hIX : I ⊆ X) :
    ∃ A : Set Piece, A.Finite ∧ Sys (S ∪ A) ∧ Tiled (S ∪ A) I X := by
  obtain ⟨t₁, ⟨q₁, a1, a2, a3⟩, amax⟩ := hS.exists_reach I
  set S₁ := S ∪ {P | P ∈ q₁} with hS₁
  have sys1 : Sys S₁ := hS.add_path a1 a2
  -- over the larger system there is still no path into `I` beyond `t₁`
  have amax1 : ∀ p' w' c, In S₁ p' → Path p' w' c → w' ≤ t₁ → t₁ < c → ¬ LeS (car p') I t₁ c := by
    intro p' w' c hp' h' h1 h2 h3
    obtain ⟨p, Q, p₂, rfl, h4, h5, h6, h7⟩ := h'.exists_piece h1 h2
    have hin : In S (Q :: p₂) := by
      intro P hP
      have hPb : t₁ < P.b := by
        rcases List.mem_cons.1 hP with rfl | hP
        · exact h7
        · exact h7.trans_le ((h5.mem_le hP).1.trans P.lt.le)
      exact ((in_append.1 hp').2 P hP).resolve_right fun h ↦
        absurd (a2.mem_le h).2 (not_le.2 hPb)
    exact amax (Q :: p₂) Q.a c hin ⟨rfl, h5⟩ h6 h2 (h3.weaken le_rfl le_rfl
      (fun x hx hx' ↦ (mem_car_right h4 (h6.trans (mem_int'.1 hx).1)).2 hx') fun x _ ↦ id)
  obtain ⟨t₂, ⟨q₂, b1, b2, b3⟩, bmin⟩ := sys1.exists_coreach X
  set S₂ := S₁ ∪ {P | P ∈ q₂} with hS₂
  have sys2 : Sys S₂ := sys1.add_path b1 b2
  have i1 : In S₂ q₁ := fun P hP ↦ Or.inl (Or.inr hP)
  have i2 : In S₂ q₂ := fun P hP ↦ Or.inr hP
  have hfin : ({P | P ∈ q₁} ∪ {P | P ∈ q₂} : Set Piece).Finite :=
    (List.finite_toSet q₁).union (List.finite_toSet q₂)
  have he2 : S₂ = S ∪ ({P | P ∈ q₁} ∪ {P | P ∈ q₂}) := by rw [hS₂, hS₁, union_assoc]
  have hempty : ∀ t : L, int t t = ∅ := fun t ↦ by simp [int]
  rcases lt_trichotomy t₂ t₁ with hlt | heq | hlt
  · -- the two paths overlap, so they have the same pieces between `t₂` and `t₁`
    obtain ⟨q, r, r', rfl, h1, h2, h3, h4⟩ := sys2.s0.common _ q₂ q₁ t₂ t₁ ⊤ ⊥ le_rfl i2 i1 b2 a2
      bot_le hlt le_top (((LeS.of_small a3).trans (LeS.of_subset hIX)).trans
        (b3.weaken le_rfl le_top (fun x _ ↦ id) fun x _ ↦ id))
    refine ⟨_, hfin, he2 ▸ sys2, q₁, [], r, t₁, t₁, he2 ▸ i1, in_nil, he2 ▸ (in_append.1 i2).2, a2,
      rfl, h3, a3, small_empty.mono (by simp [hempty]), small_empty.mono (by simp [car_nil]), ?_⟩
    exact b3.weaken hlt.le le_rfl (fun x _ ↦ id)
      fun x hx hx' ↦ (mem_car_right h2 (mem_int'.1 hx).1).1 hx'
  · subst heq
    exact ⟨_, hfin, he2 ▸ sys2, q₁, [], q₂, t₂, t₂, he2 ▸ i1, in_nil, he2 ▸ i2, a2,
      rfl, b2, a3, small_empty.mono (by simp [hempty]), small_empty.mono (by simp [car_nil]), b3⟩
  · -- one more new piece between `t₁` and `t₂`
    obtain ⟨P, hP, rfl, rfl, h1, h2⟩ := sys1.exists_new hlt hIX
      (fun p d w hp h _ h2 h3 ↦ bmin p d w hp h h2 h3)
      (fun p w' c hp h h1 h2 _ ↦ amax1 p w' c hp h h1 h2)
    have hnew : New S₂ P :=
      (sys1.s0.extend_path (b1.mono NG_sub) b2).2 P hP.1 (Or.inr le_rfl)
    have sys3 : Sys (S₂ ∪ {Q | Q ∈ [P]}) :=
      sys2.add_path (in_cons.2 ⟨Or.inr ⟨hnew, hP.2⟩, in_nil⟩) (path_single P)
    have he3 : S₂ ∪ {Q | Q ∈ [P]} = S ∪ ({P | P ∈ q₁} ∪ {P | P ∈ q₂} ∪ {Q | Q ∈ [P]}) := by
      rw [he2, union_assoc]
    refine ⟨_, hfin.union (List.finite_toSet [P]), he3 ▸ sys3, q₁, [P], q₂, P.a, P.b,
      he3 ▸ i1.mono subset_union_left, he3 ▸ fun Q hQ ↦ Or.inr hQ,
      he3 ▸ i2.mono subset_union_left, a2, path_single P, b2, a3, ?_, ?_, b3⟩
    · refine small_empty.mono fun x hx ↦ hx.1.2 ?_
      exact ⟨P, by simp, h1 x hx.2 hx.1.1⟩
    · refine small_empty.mono fun x hx ↦ hx.2 (h2 ?_)
      obtain ⟨Q, hQ, hxQ⟩ := hx.1
      exact (List.mem_singleton.1 hQ) ▸ hxQ

end CyclicFlats
