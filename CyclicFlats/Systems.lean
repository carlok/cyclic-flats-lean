import CyclicFlats.Split

/-!
# Pieces, paths and systems

A piece is a set on an interval `[a, b)`. A path is a finite list of pieces on consecutive
intervals; a path from `⊥` to `⊤` is a tiling. The rule that makes the construction work is `S0`:
if a path `p` starts at `u`, a path `p'` ends at `v > u`, both cover `[u, v)`, and `p'` is contained
in `p` on `[u, v)` up to a small set, then `p` and `p'` have a common piece.
-/

open Filter Set

namespace CyclicFlats

/-- A piece: a set of points on an interval of levels. -/
@[ext] structure Piece where
  a : L
  b : L
  G : Set Pt
  lt : a < b
  sub : G ⊆ int a b

/-- `Path p u w`: the pieces of `p` lie on consecutive intervals from `u` to `w`. -/
def Path : List Piece → L → L → Prop
  | [], u, w => u = w
  | P :: p, u, w => P.a = u ∧ Path p P.b w

/-- The union of the pieces of a list. -/
def car (p : List Piece) : Set Pt := {x | ∃ P ∈ p, x ∈ P.G}

/-- All pieces of `p` belong to `S`. -/
def In (S : Set Piece) (p : List Piece) : Prop := ∀ P ∈ p, P ∈ S

/-- `X` is contained in `Y` on `[u, v)` up to a small set. -/
def LeS (X Y : Set Pt) (u v : L) : Prop := Small ((X \ Y) ∩ int u v)

lemma LeS.trans {X Y Z : Set Pt} {u v : L} (h : LeS X Y u v) (h' : LeS Y Z u v) : LeS X Z u v :=
  (Small.union h h').mono fun x hx ↦ by
    by_cases hy : x ∈ Y
    exacts [Or.inr ⟨⟨hy, hx.1.2⟩, hx.2⟩, Or.inl ⟨⟨hx.1.1, hy⟩, hx.2⟩]

lemma LeS.weaken {X Y X' Y' : Set Pt} {u v u' v' : L} (h : LeS X Y u v)
    (hu : u ≤ u') (hv : v' ≤ v) (hX : ∀ x ∈ int u' v', x ∈ X' → x ∈ X)
    (hY : ∀ x ∈ int u' v', x ∈ Y → x ∈ Y') : LeS X' Y' u' v' :=
  Small.mono h fun x hx ↦ ⟨⟨hX x hx.2 hx.1.1, fun hy ↦ hx.1.2 (hY x hx.2 hy)⟩, int_mono hu hv hx.2⟩

lemma LeS.of_subset {X Y : Set Pt} {u v : L} (h : X ⊆ Y) : LeS X Y u v :=
  small_empty.mono fun _ hx ↦ hx.1.2 (h hx.1.1)

lemma LeS.of_small {X Y : Set Pt} {u v : L} (h : Small (X \ Y)) : LeS X Y u v :=
  h.mono inter_subset_left

lemma In.mono {S S' : Set Piece} (h : S ⊆ S') {p : List Piece} (hp : In S p) : In S' p :=
  fun P hP ↦ h (hp P hP)

lemma in_append {S : Set Piece} {p q : List Piece} : In S (p ++ q) ↔ In S p ∧ In S q := by
  simp only [In, List.mem_append]
  exact ⟨fun h ↦ ⟨fun P hP ↦ h P (Or.inl hP), fun P hP ↦ h P (Or.inr hP)⟩,
    fun h P hP ↦ hP.elim (h.1 P) (h.2 P)⟩

lemma in_cons {S : Set Piece} {P : Piece} {p : List Piece} : In S (P :: p) ↔ P ∈ S ∧ In S p := by
  simp [In]

lemma in_nil {S : Set Piece} : In S [] := by simp [In]

lemma car_append (p q : List Piece) : car (p ++ q) = car p ∪ car q := by
  ext x; simp only [car, List.mem_append, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨P, h | h, hx⟩
    exacts [Or.inl ⟨P, h, hx⟩, Or.inr ⟨P, h, hx⟩]
  · rintro (⟨P, h, hx⟩ | ⟨P, h, hx⟩)
    exacts [⟨P, Or.inl h, hx⟩, ⟨P, Or.inr h, hx⟩]

lemma car_cons (P : Piece) (p : List Piece) : car (P :: p) = P.G ∪ car p := by
  ext x; simp [car]

lemma car_nil : car [] = ∅ := by ext x; simp [car]

lemma sub_car {p : List Piece} {P : Piece} (h : P ∈ p) : P.G ⊆ car p := fun _ hx ↦ ⟨P, h, hx⟩

lemma path_append {p q : List Piece} {u w : L} :
    Path (p ++ q) u w ↔ ∃ v, Path p u v ∧ Path q v w := by
  induction p generalizing u with
  | nil => simp [Path]
  | cons P p ih =>
    simp only [List.cons_append, Path, ih]
    constructor
    · rintro ⟨h, v, h1, h2⟩; exact ⟨v, ⟨h, h1⟩, h2⟩
    · rintro ⟨v, ⟨h, h1⟩, h2⟩; exact ⟨h, v, h1, h2⟩

lemma Path.le {p : List Piece} {u w : L} (h : Path p u w) : u ≤ w := by
  induction p generalizing u with
  | nil => exact (show u = w from h).le
  | cons P p ih => obtain ⟨rfl, h⟩ := h; exact P.lt.le.trans (ih h)

lemma Path.eq_nil {p : List Piece} {u : L} (h : Path p u u) : p = [] := by
  cases p with
  | nil => rfl
  | cons P p => obtain ⟨h1, h⟩ := h; exact absurd (h1 ▸ P.lt.trans_le h.le) (lt_irrefl _)

lemma path_single (P : Piece) : Path [P] P.a P.b := ⟨rfl, rfl⟩

lemma Path.split_mem {p : List Piece} {u w : L} (h : Path p u w) {P : Piece} (hP : P ∈ p) :
    ∃ p₁ p₂, p = p₁ ++ P :: p₂ ∧ Path p₁ u P.a ∧ Path p₂ P.b w := by
  obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hP
  obtain ⟨v, h1, h2, h3⟩ := path_append.1 h
  exact ⟨p₁, p₂, rfl, h2 ▸ h1, h3⟩

lemma Path.mem_le {p : List Piece} {u w : L} (h : Path p u w) {P : Piece} (hP : P ∈ p) :
    u ≤ P.a ∧ P.b ≤ w := by
  obtain ⟨p₁, p₂, -, h1, h2⟩ := h.split_mem hP
  exact ⟨h1.le, h2.le⟩

lemma Path.car_sub {p : List Piece} {u w : L} (h : Path p u w) : car p ⊆ int u w := by
  rintro x ⟨P, hP, hx⟩
  exact int_mono (h.mem_le hP).1 (h.mem_le hP).2 (P.sub hx)

lemma mem_car_left {p q : List Piece} {v w : L} (hq : Path q v w) {x : Pt}
    (hx : ps x < v) : x ∈ car (p ++ q) ↔ x ∈ car p := by
  rw [car_append]
  exact ⟨fun h ↦ h.resolve_right fun h ↦ absurd (mem_int'.1 (hq.car_sub h)).1 (not_le.2 hx), Or.inl⟩

lemma mem_car_right {p q : List Piece} {u v : L} (hp : Path p u v) {x : Pt}
    (hx : v ≤ ps x) : x ∈ car (p ++ q) ↔ x ∈ car q := by
  rw [car_append]
  exact ⟨fun h ↦ h.resolve_left fun h ↦ absurd (mem_int'.1 (hp.car_sub h)).2 (not_lt.2 hx), Or.inr⟩

lemma mem_car_left' {p₁ p₂ : List Piece} {P : Piece} {w : L} (h2 : Path p₂ P.b w) {x : Pt}
    (hx : ps x < P.a) : x ∈ car (p₁ ++ P :: p₂) ↔ x ∈ car p₁ :=
  mem_car_left (show Path (P :: p₂) P.a w from ⟨rfl, h2⟩) hx

lemma mem_car_right' {p₁ p₂ : List Piece} {P : Piece} {u : L} (h1 : Path p₁ u P.a) {x : Pt}
    (hx : P.b ≤ ps x) : x ∈ car (p₁ ++ P :: p₂) ↔ x ∈ car p₂ := by
  rw [mem_car_right h1 (P.lt.le.trans hx)]
  exact mem_car_right (p := [P]) (path_single P) hx

/-- The piece of a path that covers a level. -/
lemma Path.exists_piece {p : List Piece} {u w t : L} (h : Path p u w) (h1 : u ≤ t) (h2 : t < w) :
    ∃ p₁ P p₂, p = p₁ ++ P :: p₂ ∧ Path p₁ u P.a ∧ Path p₂ P.b w ∧ P.a ≤ t ∧ t < P.b := by
  induction p generalizing u with
  | nil => exact absurd (show u = w from h) (h1.trans_lt h2).ne
  | cons P p ih =>
    obtain ⟨rfl, h⟩ := h
    by_cases ht : t < P.b
    · exact ⟨[], P, p, rfl, rfl, h, h1, ht⟩
    · obtain ⟨p₁, Q, p₂, rfl, h3, h4, h5, h6⟩ := ih h (not_lt.1 ht)
      exact ⟨P :: p₁, Q, p₂, rfl, ⟨rfl, h3⟩, h4, h5, h6⟩

/-- The rule on common pieces. -/
def S0 (S : Set Piece) : Prop :=
  ∀ p p' u v w w', In S p → In S p' → Path p u w → Path p' w' v → w' ≤ u → u < v → v ≤ w →
    LeS (car p') (car p) u v → ∃ P ∈ p, P ∈ p'

/-- New pieces over a system. -/
structure New (S : Set Piece) (P : Piece) : Prop where
  n1 : ∀ p d w, In S p → Path p d w → P.a ≤ d → d < P.b → P.b ≤ w → ¬ LeS P.G (car p) d P.b
  n2 : ∀ p w' c, In S p → Path p w' c → w' ≤ P.a → P.a < c → c ≤ P.b → ¬ LeS (car p) P.G P.a c

/-- A piece that is not small at its right end and whose complement is not small at its left
end. -/
structure Good (P : Piece) : Prop where
  right : ∀ x, P.a ≤ x → x < P.b → ¬ Small (P.G ∩ int x P.b)
  left : ∀ x, P.a < x → x ≤ P.b → ¬ Small (int P.a x \ P.G)

/-- The new and good pieces. -/
def NG (S : Set Piece) : Set Piece := {P | New S P ∧ Good P}

lemma S0.mixedA {S : Set Piece} (hS : S0 S) : ∀ (n : ℕ) (p p' : List Piece) (u v w w' : L),
    p'.length ≤ n → In S p → In (S ∪ {P | New S P}) p' → Path p u w → Path p' w' v → w' ≤ u →
    u < v → v ≤ w → LeS (car p') (car p) u v → ∃ P ∈ p, P ∈ p' := by
  intro n
  induction n with
  | zero =>
    intro p p' u v w w' hn hp hp' h h' h1 h2 h3 h4
    have : p' = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    exact hS _ _ _ _ _ _ hp in_nil h h' h1 h2 h3 h4
  | succ n ih =>
    intro p p' u v w w' hn hp hp' h h' h1 h2 h3 h4
    by_cases hall : In S p'
    · exact hS _ _ _ _ _ _ hp hall h h' h1 h2 h3 h4
    simp only [In, not_forall] at hall
    obtain ⟨P, hP, hPS⟩ := hall
    have hnew : New S P := (hp' P hP).resolve_left hPS
    obtain ⟨p₁, p₂, rfl, h5, h6⟩ := h'.split_mem hP
    obtain ⟨hi1, hi2⟩ := in_append.1 hp'
    have hi2 := (in_cons.1 hi2).2
    simp only [List.length_append, List.length_cons] at hn
    have hPlt := P.lt
    by_cases hb : P.b ≤ u
    · obtain ⟨Q, hQ, hQ'⟩ := ih p p₂ u v w P.b (by omega) hp hi2 h h6 hb h2 h3
        (h4.weaken le_rfl le_rfl
          (fun x hx hx' ↦ (mem_car_right' h5 (hb.trans (mem_int'.1 hx).1)).2 hx') fun x _ ↦ id)
      exact ⟨Q, hQ, by simp [hQ']⟩
    by_cases ha : u < P.a
    · obtain ⟨Q, hQ, hQ'⟩ := ih p p₁ u P.a w w' (by omega) hp hi1 h h5 h1 ha
        (hPlt.le.trans (h6.le.trans h3))
        (h4.weaken le_rfl (hPlt.le.trans h6.le)
          (fun x hx hx' ↦ (mem_car_left' h6 (mem_int'.1 hx).2).2 hx') fun x _ ↦ id)
      exact ⟨Q, hQ, by simp [hQ']⟩
    · exact absurd (h4.weaken le_rfl h6.le (fun x _ hx ↦ sub_car hP hx) fun x _ ↦ id)
        (hnew.n1 p u w hp h (not_lt.1 ha) (not_le.1 hb) (h6.le.trans h3))

lemma S0.mixedB {S : Set Piece} (hS : S0 S) : ∀ (n : ℕ) (p p' : List Piece) (u v w w' : L),
    p.length ≤ n → In (S ∪ {P | New S P}) p → In S p' → Path p u w → Path p' w' v → w' ≤ u →
    u < v → v ≤ w → LeS (car p') (car p) u v → ∃ P ∈ p, P ∈ p' := by
  intro n
  induction n with
  | zero =>
    intro p p' u v w w' hn hp hp' h h' h1 h2 h3 h4
    have : p = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    exact hS _ _ _ _ _ _ in_nil hp' h h' h1 h2 h3 h4
  | succ n ih =>
    intro p p' u v w w' hn hp hp' h h' h1 h2 h3 h4
    by_cases hall : In S p
    · exact hS _ _ _ _ _ _ hall hp' h h' h1 h2 h3 h4
    simp only [In, not_forall] at hall
    obtain ⟨P, hP, hPS⟩ := hall
    have hnew : New S P := (hp P hP).resolve_left hPS
    obtain ⟨p₁, p₂, rfl, h5, h6⟩ := h.split_mem hP
    obtain ⟨hi1, hi2⟩ := in_append.1 hp
    have hi2 := (in_cons.1 hi2).2
    simp only [List.length_append, List.length_cons] at hn
    have hPlt := P.lt
    by_cases ha : v ≤ P.a
    · obtain ⟨Q, hQ, hQ'⟩ := ih p₁ p' u v P.a w' (by omega) hi1 hp' h5 h' h1 h2 ha
        (h4.weaken le_rfl le_rfl (fun x _ ↦ id)
          fun x hx hx' ↦ (mem_car_left' h6 ((mem_int'.1 hx).2.trans_le ha)).1 hx')
      exact ⟨Q, by simp [hQ], hQ'⟩
    by_cases hb : P.b < v
    · obtain ⟨Q, hQ, hQ'⟩ := ih p₂ p' P.b v w w' (by omega) hi2 hp' h6 h'
        (h1.trans (h5.le.trans hPlt.le)) hb h3
        (h4.weaken (h5.le.trans hPlt.le) le_rfl (fun x _ ↦ id)
          fun x hx hx' ↦ (mem_car_right' h5 (mem_int'.1 hx).1).1 hx')
      exact ⟨Q, by simp [hQ], hQ'⟩
    · refine absurd (h4.weaken h5.le le_rfl (fun x _ ↦ id) fun x hx hx' ↦ ?_)
        (hnew.n2 p' w' v hp' h' (h1.trans h5.le) (not_le.1 ha) (not_lt.1 hb))
      rw [mem_int'] at hx
      rw [mem_car_right h5 hx.1] at hx'
      exact (mem_car_left (p := [P]) h6 (hx.2.trans_le (not_lt.1 hb))).1 hx' |>.elim
        fun Q hQ ↦ by simpa using (List.mem_singleton.1 hQ.1) ▸ hQ.2

lemma S0.insert_new {S : Set Piece} (hS : S0 S) {G : Piece} (hG : New S G) : S0 (insert G S) := by
  have h0 : insert G S ⊆ S ∪ {P | New S P} := insert_subset (Or.inr hG) subset_union_left
  have h1 : ∀ p, In (insert G S) p → G ∉ p → In S p := fun p hp hGp P hP ↦
    (hp P hP).resolve_left fun h ↦ hGp (h ▸ hP)
  intro p p' u v w w' hp hp' h h' a1 a2 a3 a4
  by_cases hGp : G ∈ p
  · by_cases hGp' : G ∈ p'
    · exact ⟨G, hGp, hGp'⟩
    · exact hS.mixedB _ p p' u v w w' le_rfl (hp.mono h0) (h1 p' hp' hGp') h h' a1 a2 a3 a4
  · exact hS.mixedA _ p p' u v w w' le_rfl (h1 p hp hGp) (hp'.mono h0) h h' a1 a2 a3 a4

lemma New.persist {S : Set Piece} {P G : Piece} (hP : New S P) (hd : G.b ≤ P.a ∨ P.b ≤ G.a) :
    New (insert G S) P := by
  have hGlt := G.lt
  constructor
  · intro p d w hp h h1 h2 h3 h4
    by_cases hGp : G ∈ p
    · obtain ⟨p₁, p₂, rfl, h5, h6⟩ := h.split_mem hGp
      have h7 : P.b ≤ G.a := hd.resolve_left fun h7 ↦
        absurd (h5.le.trans_lt (hGlt.trans_le (h7.trans h1))) (lt_irrefl _)
      have hi : In S p₁ := fun Q hQ ↦ ((in_append.1 hp).1 Q hQ).resolve_left fun he ↦ by
        subst he; exact absurd (h5.mem_le hQ).2 (not_le.2 hGlt)
      exact hP.n1 p₁ d G.a hi h5 h1 h2 h7 (h4.weaken le_rfl le_rfl (fun x _ ↦ id)
        fun x hx hx' ↦ (mem_car_left' h6 ((mem_int'.1 hx).2.trans_le h7)).1 hx')
    · exact hP.n1 p d w (fun Q hQ ↦ (hp Q hQ).resolve_left fun he ↦ hGp (he ▸ hQ)) h h1 h2 h3 h4
  · intro p w' c hp h h1 h2 h3 h4
    by_cases hGp : G ∈ p
    · obtain ⟨p₁, p₂, rfl, h5, h6⟩ := h.split_mem hGp
      have h7 : G.b ≤ P.a := hd.resolve_right fun h7 ↦
        absurd (hGlt.trans_le (h6.le.trans (h3.trans h7))) (lt_irrefl _)
      have hi : In S p₂ := fun Q hQ ↦
        ((in_cons.1 (in_append.1 hp).2).2 Q hQ).resolve_left fun he ↦ by
          subst he; exact absurd (h6.mem_le hQ).1 (not_le.2 hGlt)
      exact hP.n2 p₂ G.b c hi h6 h7 h2 h3 (h4.weaken le_rfl le_rfl
        (fun x hx hx' ↦ (mem_car_right' h5 (h7.trans (mem_int'.1 hx).1)).2 hx') fun x _ ↦ id)
    · exact hP.n2 p w' c (fun Q hQ ↦ (hp Q hQ).resolve_left fun he ↦ hGp (he ▸ hQ)) h h1 h2 h3 h4

/-- The pieces of a path whose pieces are old or new can be added to the system. -/
lemma S0.extend_path {S : Set Piece} (hS : S0 S) {q : List Piece} {a b : L}
    (hq : In (S ∪ {P | New S P}) q) (h : Path q a b) :
    S0 (S ∪ {P | P ∈ q}) ∧
      ∀ P, New S P → (b ≤ P.a ∨ P.b ≤ a) → New (S ∪ {P | P ∈ q}) P := by
  induction q generalizing a with
  | nil => exact ⟨by simpa using hS, fun P hP _ ↦ by simpa using hP⟩
  | cons G q ih =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨hG, hq⟩ := in_cons.1 hq
    obtain ⟨ih1, ih2⟩ := ih hq h
    have he : S ∪ {P | P ∈ G :: q} = insert G (S ∪ {P | P ∈ q}) := by
      ext P; simp only [List.mem_cons, mem_union, mem_ofPred_eq, mem_insert_iff]; tauto
    rw [he]
    have hGlt := G.lt
    rcases hG with hG | hG
    · rw [insert_eq_of_mem (Or.inl hG)]
      exact ⟨ih1, fun P hP hd ↦ ih2 P hP (hd.imp id fun h ↦ h.trans hGlt.le)⟩
    · refine ⟨ih1.insert_new (ih2 G hG (Or.inr le_rfl)), fun P hP hd ↦ ?_⟩
      exact (ih2 P hP (hd.imp id fun h ↦ h.trans hGlt.le)).persist
        (hd.imp (fun h' ↦ h.le.trans h') id)

/-- Under the rule on common pieces, the two paths have the same pieces between `u` and `v`. -/
lemma S0.common {S : Set Piece} (hS : S0 S) : ∀ (n : ℕ) (p p' : List Piece) (u v w w' : L),
    p.length + p'.length ≤ n → In S p → In S p' → Path p u w → Path p' w' v → w' ≤ u → u < v →
    v ≤ w → LeS (car p') (car p) u v →
    ∃ q r r', p = q ++ r ∧ p' = r' ++ q ∧ Path q u v ∧ Path r v w ∧ Path r' w' u := by
  intro n
  induction n with
  | zero =>
    intro p p' u v w w' hn hp hp' h h' h1 h2 h3 h4
    obtain ⟨P, hP, -⟩ := hS _ _ _ _ _ _ hp hp' h h' h1 h2 h3 h4
    have : p = [] := List.length_eq_zero_iff.1 (by omega)
    simp [this] at hP
  | succ n ih =>
    intro p p' u v w w' hn hp hp' h h' h1 h2 h3 h4
    obtain ⟨P, hP, hP'⟩ := hS _ _ _ _ _ _ hp hp' h h' h1 h2 h3 h4
    obtain ⟨p₁, p₂, rfl, a1, a2⟩ := h.split_mem hP
    obtain ⟨p₁', p₂', rfl, b1, b2⟩ := h'.split_mem hP'
    have hPlt := P.lt
    simp only [List.length_append, List.length_cons] at hn
    -- the part before `P`
    have hleft : ∃ r', p₁' = r' ++ p₁ ∧ Path r' w' u := by
      rcases a1.le.eq_or_lt with hu | hu
      · have : p₁ = [] := Path.eq_nil (u := u) (by rw [← hu] at a1; exact a1)
        subst this
        exact ⟨p₁', by simp, hu ▸ b1⟩
      · obtain ⟨q, r, r', rfl, rfl, c1, c2, c3⟩ := ih p₁ p₁' u P.a P.a w' (by omega)
          (in_append.1 hp).1 (in_append.1 hp').1 a1 b1 h1 hu le_rfl
          (h4.weaken le_rfl (hPlt.le.trans b2.le)
            (fun x hx hx' ↦ (mem_car_left' b2 (mem_int'.1 hx).2).2 hx')
            fun x hx hx' ↦ (mem_car_left' a2 (mem_int'.1 hx).2).1 hx')
        have : r = [] := c2.eq_nil
        subst this
        exact ⟨r', by simp, c3⟩
    have hright : ∃ r, p₂ = p₂' ++ r ∧ Path r v w := by
      rcases b2.le.eq_or_lt with hv | hv
      · have : p₂' = [] := Path.eq_nil (u := v) (by rw [hv] at b2; exact b2)
        subst this
        exact ⟨p₂, by simp, hv ▸ a2⟩
      · obtain ⟨q, r, r', rfl, rfl, c1, c2, c3⟩ := ih p₂ p₂' P.b v w P.b (by omega)
          (in_cons.1 (in_append.1 hp).2).2 (in_cons.1 (in_append.1 hp').2).2 a2 b2 le_rfl hv h3
          (h4.weaken (a1.le.trans hPlt.le) le_rfl
            (fun x hx hx' ↦ (mem_car_right' b1 (mem_int'.1 hx).1).2 hx')
            fun x hx hx' ↦ (mem_car_right' a1 (mem_int'.1 hx).1).1 hx')
        have : r' = [] := c3.eq_nil
        subst this
        exact ⟨r, by simp, c2⟩
    obtain ⟨r', rfl, c1⟩ := hleft
    obtain ⟨r, rfl, c2⟩ := hright
    exact ⟨p₁ ++ P :: p₂', r, r', by simp, by simp,
      path_append.2 ⟨P.a, a1, rfl, b2⟩, c2, c1⟩

/-- Between any two levels there is a level through which tilings pass. -/
def Dns (S : Set Piece) : Prop :=
  ∀ x y : L, x < y → ∃ c p q, x < c ∧ c < y ∧ In S p ∧ In S q ∧ Path p ⊥ c ∧ Path q c ⊤

/-- A system: the rule on common pieces, good pieces, dense levels, fewer than continuum many
pieces. -/
structure Sys (S : Set Piece) : Prop where
  s0 : S0 S
  good : ∀ P ∈ S, Good P
  dns : Dns S
  card : Cardinal.mk S < Cardinal.continuum

lemma Path.last {p : List Piece} {u w : L} (h : Path p u w) (hne : u < w) :
    ∃ p₀ Q, p = p₀ ++ [Q] ∧ Q.b = w ∧ Path p₀ u Q.a := by
  rcases List.eq_nil_or_concat p with rfl | ⟨p₀, Q, rfl⟩
  · exact absurd (show u = w from h) hne.ne
  · rw [List.concat_eq_append] at h ⊢
    obtain ⟨v, h1, h2, h3⟩ := path_append.1 h
    exact ⟨p₀, Q, rfl, h3, h2 ▸ h1⟩

lemma car_not_small {p : List Piece} {w' c a : L} (hp : ∀ P ∈ p, Good P) (h : Path p w' c)
    (h1 : w' ≤ a) (h2 : a < c) : ¬ Small (car p ∩ int a c) := by
  obtain ⟨p₀, Q, rfl, rfl, h3⟩ := h.last (h1.trans_lt h2)
  intro hs
  refine (hp Q (by simp)).right (max a Q.a) (le_max_right _ _) (max_lt h2 Q.lt) (hs.mono ?_)
  exact fun x hx ↦ ⟨sub_car (by simp) hx.1, int_mono (le_max_left _ _) le_rfl hx.2⟩

lemma compl_not_small {p : List Piece} {d w b : L} (hp : ∀ P ∈ p, Good P) (h : Path p d w)
    (h1 : d < b) (h2 : b ≤ w) : ¬ Small (int d b \ car p) := by
  cases p with
  | nil => exact absurd (show d = w from h) (h1.trans_le h2).ne
  | cons Q p =>
    obtain ⟨rfl, h⟩ := h
    intro hs
    refine (hp Q (by simp)).left (min b Q.b) (lt_min h1 Q.lt) (min_le_right _ _) (hs.mono ?_)
    intro x hx
    refine ⟨int_mono le_rfl (min_le_left _ _) hx.1, fun hx' ↦ hx.2 ?_⟩
    have h3 := (mem_car_left (p := [Q]) h ((mem_int'.1 hx.1).2.trans_le (min_le_right _ _))).1 hx'
    obtain ⟨R, hR, hxR⟩ := h3
    exact (List.mem_singleton.1 hR) ▸ hxR

/-- The first level of a path. -/
def fstL (a : L) : List Piece → L
  | [] => a
  | P :: _ => P.a

/-- The last level of a path. -/
def lstL (b : L) : List Piece → L
  | [] => b
  | [P] => P.b
  | _ :: Q :: p => lstL b (Q :: p)

lemma fstL_eq {a : L} {p : List Piece} {d w : L} (h : Path p d w) (hne : d < w) :
    fstL a p = d := by
  cases p with
  | nil => exact absurd (show d = w from h) hne.ne
  | cons P p => exact h.1

lemma lstL_eq {b : L} {p : List Piece} {d w : L} (h : Path p d w) (hne : d < w) :
    lstL b p = w := by
  induction p generalizing d with
  | nil => exact absurd (show d = w from h) hne.ne
  | cons P p ih =>
    cases p with
    | nil => exact h.2
    | cons Q p => exact ih h.2 (Q.lt.trans_le h.2.2.le |> fun h' ↦ h.2.1 ▸ h')

/-- The sets that a new piece has to split. -/
def toSplit (a b : L) (I X : Set Pt) (p : List Piece) : Bool → Set Pt
  | true => ((X \ I) \ car p) ∩ int (fstL a p) b
  | false => (car p ∩ (X \ I)) ∩ int a (lstL b p)

lemma exists_split_paths {S : Set Piece} (hS : Cardinal.mk S < Cardinal.continuum) (a b : L)
    (I X : Set Pt) : ∃ H : Set Pt, ∀ p, In S p → ∀ i, ¬ Small (toSplit a b I X p i) →
      ¬ Small (toSplit a b I X p i ∩ H) ∧ ¬ Small (toSplit a b I X p i \ H) := by
  have hc : Cardinal.mk (List S × Bool) < Cardinal.continuum := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    have h1 := (Cardinal.mk_list_le_max S).trans_lt (max_lt Cardinal.aleph0_lt_continuum hS)
    exact Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum h1
      ((Cardinal.mk_lt_aleph0 (α := Bool)).trans Cardinal.aleph0_lt_continuum)
  obtain ⟨H, hH⟩ := exists_split hc fun i ↦ toSplit a b I X (i.1.map Subtype.val) i.2
  refine ⟨H, fun p hp i ↦ ?_⟩
  have h1 : (p.attach.map fun P ↦ (⟨P.1, hp P.1 P.2⟩ : S)).map Subtype.val = p := by
    simp [List.map_map, Function.comp_def]
  have := hH (p.attach.map fun P ↦ ⟨P.1, hp P.1 P.2⟩, i)
  simpa only [h1] using this

/-- **New pieces exist.** -/
theorem Sys.exists_new {S : Set Piece} (hS : Sys S) {a b : L} (hab : a < b) {I X : Set Pt}
    (hIX : I ⊆ X)
    (hsm : ∀ p d w, In S p → Path p d w → a ≤ d → d < b → b ≤ w → ¬ LeS X (car p) d b)
    (hbg : ∀ p w' c, In S p → Path p w' c → w' ≤ a → a < c → c ≤ b → ¬ LeS (car p) I a c) :
    ∃ P ∈ NG S, P.a = a ∧ P.b = b ∧ (∀ x ∈ int a b, x ∈ I → x ∈ P.G) ∧ P.G ⊆ X := by
  obtain ⟨H, hH⟩ := exists_split_paths hS.card a b I X
  set G : Set Pt := (I ∪ (X ∩ H)) ∩ int a b with hG
  have n1 : ∀ p d w, In S p → Path p d w → a ≤ d → d < b → b ≤ w → ¬ LeS G (car p) d b := by
    intro p d w hp h h1 h2 h3 h4
    have hfs : fstL a p = d := fstL_eq h (h2.trans_le h3)
    have hT : ¬ Small (toSplit a b I X p true) := fun hs ↦ by
      refine hsm _ d w hp h h1 h2 h3 ((Small.union h4 hs).mono fun x hx ↦ ?_)
      by_cases hxI : x ∈ I
      · exact Or.inl ⟨⟨⟨Or.inl hxI, int_mono h1 le_rfl hx.2⟩, hx.1.2⟩, hx.2⟩
      · refine Or.inr ⟨⟨⟨hx.1.1, hxI⟩, hx.1.2⟩, ?_⟩
        rw [hfs]; exact hx.2
    refine (hH p hp _ hT).1 (Small.mono h4 fun x hx ↦ ?_)
    obtain ⟨⟨⟨⟨hxX, hxI⟩, hxp⟩, hxi⟩, hxH⟩ := hx
    rw [hfs] at hxi
    exact ⟨⟨⟨Or.inr ⟨hxX, hxH⟩, int_mono h1 le_rfl hxi⟩, hxp⟩, hxi⟩
  have n2 : ∀ p w' c, In S p → Path p w' c → w' ≤ a → a < c → c ≤ b → ¬ LeS (car p) G a c := by
    intro p w' c hp h h1 h2 h3 h4
    have hls : lstL b p = c := lstL_eq h (h1.trans_lt h2)
    have hT : ¬ Small (toSplit a b I X p false) := fun hs ↦ by
      refine hbg _ w' c hp h h1 h2 h3 ((Small.union h4 hs).mono fun x hx ↦ ?_)
      by_cases hxX : x ∈ X
      · refine Or.inr ⟨⟨hx.1.1, hxX, hx.1.2⟩, ?_⟩
        rw [hls]; exact hx.2
      · exact Or.inl ⟨⟨hx.1.1, fun hxG ↦ hxG.1.elim (fun h ↦ hxX (hIX h)) fun h ↦ hxX h.1⟩, hx.2⟩
    refine (hH p hp _ hT).2 (Small.mono h4 fun x hx ↦ ?_)
    obtain ⟨⟨⟨hxp, hxX, hxI⟩, hxi⟩, hxH⟩ := hx
    rw [hls] at hxi
    exact ⟨⟨hxp, fun hxG ↦ hxG.1.elim hxI fun h ↦ hxH h.2⟩, hxi⟩
  refine ⟨⟨a, b, G, hab, inter_subset_right⟩, ⟨⟨n1, n2⟩, ⟨fun x h1 h2 hs ↦ ?_, fun x h1 h2 hs ↦ ?_⟩⟩,
    rfl, rfl, fun x hx hxI ↦ ⟨Or.inl hxI, hx⟩, fun x hx ↦ hx.1.elim (fun h ↦ hIX h) fun h ↦ h.1⟩
  · obtain ⟨c, p, q, c1, c2, -, hq, -, hq'⟩ := hS.dns x b h2
    exact n1 q c ⊤ hq hq' (h1.trans c1.le) c2 le_top
      (hs.mono fun y hy ↦ ⟨hy.1.1, int_mono c1.le le_rfl hy.2⟩)
  · obtain ⟨c, p, q, c1, c2, hp, -, hp', -⟩ := hS.dns a x h1
    exact n2 p ⊥ c hp hp' bot_le c1 (c2.le.trans h2)
      (hs.mono fun y hy ↦ ⟨int_mono le_rfl c2.le hy.2, hy.1.2⟩)

end CyclicFlats
