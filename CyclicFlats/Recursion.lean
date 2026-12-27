import CyclicFlats.Extend

/-!
# The recursion

A countable system to start with, and a recursion of length continuum that treats all pairs
`I ⊆ X`. The scheme (one pair at a time, along the initial ordinal of the continuum) goes back to
Bowler and Geschke.
-/

open Filter Set

namespace CyclicFlats

/-! ### The first system -/

/-- A dense sequence of levels. -/
noncomputable def dq (n : ℕ) : L := TopologicalSpace.denseSeq L n

/-- Countably many different binary sequences. -/
def sq (n : ℕ) : ℕ → Bool := fun i ↦ decide (i = n)

lemma sq_inj {n m : ℕ} (h : sq n = sq m) : n = m := by
  have := congrFun h n
  simpa [sq] using this

/-- The pieces `col ∩ [⊥, q)` and `col ∩ [q, ⊤)`, with a different column for each `q`. -/
def baseS : Set Piece := {P | ∃ n, ((P.a = ⊥ ∧ P.b = dq n) ∨ (P.a = dq n ∧ P.b = ⊤)) ∧
  P.G = col (sq n) ∩ int P.a P.b}

lemma baseS_s0 : S0 baseS := by
  classical
  intro p p' u v w w' hp hp' h h' h1 h2 h3 h4
  obtain ⟨p₁, P, p₂, rfl, a1, a2, a3, a4⟩ := h.exists_piece le_rfl (h2.trans_le h3)
  obtain ⟨p₁', Q, p₂', rfl, b1, b2, b3, b4⟩ := h'.exists_piece h1 h2
  have hPu : P.a = u := le_antisymm a3 a1.le
  obtain ⟨n, hn, hnG⟩ := hp P (by simp)
  obtain ⟨m, hm, hmG⟩ := hp' Q (by simp)
  have hmin : u < min P.b Q.b := lt_min a4 b4
  have hnm : n = m := by
    by_contra hne
    refine not_small_pat hmin {sq n, sq m} (fun t ↦ decide (t = sq m)) (Small.mono h4 ?_)
    rintro x ⟨hx, hpat⟩
    have hxP : x ∈ int P.a P.b := int_mono a3 (min_le_left _ _) hx
    have hxQ : x ∈ int Q.a Q.b := int_mono b3 (min_le_right _ _) hx
    have c1 : x ∉ col (sq n) := by
      have := hpat (sq n) (by simp)
      simpa [show sq n ≠ sq m from fun h ↦ hne (sq_inj h)] using this
    have c2 : x ∈ col (sq m) := by simpa using hpat (sq m) (by simp)
    refine ⟨⟨sub_car (P := Q) (by simp) (hmG ▸ ⟨c2, hxQ⟩), fun hx' ↦ c1 ?_⟩,
      int_mono le_rfl ((min_le_right _ _).trans b2.le) hx⟩
    have := mem_piece a1 a2 hxP hx'
    rw [hnG] at this
    exact this.1
  subst hnm
  have hab : P.a = Q.a ∧ P.b = Q.b := by
    have hPlt := P.lt
    have hQlt := Q.lt
    rcases hn with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hm with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · exact ⟨e1.trans f1.symm, e2.trans f2.symm⟩
    · rw [f1, ← hPu, ← e2] at b3; exact absurd b3 (not_le.2 hPlt)
    · rw [f2, ← hPu, ← e1] at b4; exact absurd b4 (lt_irrefl _)
    · exact ⟨e1.trans f1.symm, e2.trans f2.symm⟩
  have hPQ : P = Q := Piece.ext hab.1 hab.2 (by rw [hnG, hmG, hab.1, hab.2])
  exact ⟨P, by simp, by simp [hPQ]⟩

lemma baseS_good : ∀ P ∈ baseS, Good P := by
  rintro P ⟨n, -, hG⟩
  constructor
  · intro x h1 h2 hs
    refine not_small_pat h2 {sq n} (fun _ ↦ true) (hs.mono ?_)
    rintro y ⟨hy, hp⟩
    refine ⟨hG ▸ ⟨by simpa using hp (sq n) (by simp), int_mono h1 le_rfl hy⟩, hy⟩
  · intro x h1 h2 hs
    refine not_small_pat h1 {sq n} (fun _ ↦ false) (hs.mono ?_)
    rintro y ⟨hy, hp⟩
    refine ⟨hy, fun hyG ↦ ?_⟩
    rw [hG] at hyG
    have := hp (sq n) (by simp)
    simp [hyG.1] at this

lemma baseS_dns : Dns baseS := by
  intro x y hxy
  obtain ⟨c, ⟨n, rfl⟩, h1, h2⟩ := (TopologicalSpace.denseRange_denseSeq L).exists_between hxy
  have h3 : ⊥ < dq n := bot_le.trans_lt h1
  have h4 : dq n < ⊤ := h2.trans_le le_top
  refine ⟨dq n, [⟨⊥, dq n, col (sq n) ∩ int ⊥ (dq n), h3, inter_subset_right⟩],
    [⟨dq n, ⊤, col (sq n) ∩ int (dq n) ⊤, h4, inter_subset_right⟩], h1, h2, ?_, ?_,
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  · intro P hP
    rw [List.mem_singleton.1 hP]
    exact ⟨n, Or.inl ⟨rfl, rfl⟩, rfl⟩
  · intro P hP
    rw [List.mem_singleton.1 hP]
    exact ⟨n, Or.inr ⟨rfl, rfl⟩, rfl⟩

lemma baseS_countable : baseS.Countable := by
  have h : baseS ⊆ ⋃ n, ({P | P.a = ⊥ ∧ P.b = dq n ∧ P.G = col (sq n) ∩ int P.a P.b} ∪
      {P | P.a = dq n ∧ P.b = ⊤ ∧ P.G = col (sq n) ∩ int P.a P.b}) := by
    rintro P ⟨n, h | h, hG⟩
    · exact mem_iUnion.2 ⟨n, Or.inl ⟨h.1, h.2, hG⟩⟩
    · exact mem_iUnion.2 ⟨n, Or.inr ⟨h.1, h.2, hG⟩⟩
  refine (countable_iUnion fun n ↦ Countable.union ?_ ?_).mono h
  · refine (Set.Subsingleton.finite ?_).countable
    rintro P ⟨h1, h2, h3⟩ Q ⟨h4, h5, h6⟩
    exact Piece.ext (h1.trans h4.symm) (h2.trans h5.symm) (by rw [h3, h6, h1, h2, h4, h5])
  · refine (Set.Subsingleton.finite ?_).countable
    rintro P ⟨h1, h2, h3⟩ Q ⟨h4, h5, h6⟩
    exact Piece.ext (h1.trans h4.symm) (h2.trans h5.symm) (by rw [h3, h6, h1, h2, h4, h5])

/-! ### The recursion -/

/-- The initial ordinal of the continuum, as a type. -/
abbrev CI : Type := Cardinal.continuum.{0}.ord.ToType

lemma mk_CI : Cardinal.mk CI = Cardinal.continuum := Cardinal.mk_ord_toType _

lemma mk_Iio_CI (i : CI) : Cardinal.mk (Iio i) < Cardinal.continuum := by
  have h := Cardinal.mk_Iio_lt i (by rw [mk_CI, Ordinal.type_toType])
  rwa [mk_CI] at h

/-- The pieces added for the pair `z`. -/
noncomputable def stepA (S : Set Piece) (z : Set Pt × Set Pt) : Set Piece := by
  classical
  exact if h : Sys S ∧ z.1 ⊆ z.2 then (h.1.extend h.2).choose else ∅

lemma stepA_finite (S : Set Piece) (z : Set Pt × Set Pt) : (stepA S z).Finite := by
  unfold stepA
  split_ifs with h
  · exact (h.1.extend h.2).choose_spec.1
  · exact finite_empty

lemma stepA_sys {S : Set Piece} (hS : Sys S) (z : Set Pt × Set Pt) : Sys (S ∪ stepA S z) := by
  unfold stepA
  split_ifs with h
  · exact (h.1.extend h.2).choose_spec.2.1
  · simpa using hS

lemma stepA_tiled {S : Set Piece} (hS : Sys S) {z : Set Pt × Set Pt} (hz : z.1 ⊆ z.2) :
    Tiled (S ∪ stepA S z) z.1 z.2 := by
  have h : Sys S ∧ z.1 ⊆ z.2 := ⟨hS, hz⟩
  unfold stepA
  split_ifs
  exact (h.1.extend h.2).choose_spec.2.2

/-- The pieces added at stage `α`. -/
noncomputable def added (e : CI → Set Pt × Set Pt) : CI → Set Piece :=
  WellFounded.fix (wellFounded_lt (α := CI))
    fun α ih ↦ stepA (baseS ∪ ⋃ (β) (h : β < α), ih β h) (e α)

/-- The system before stage `α`. -/
noncomputable def before (e : CI → Set Pt × Set Pt) (α : CI) : Set Piece :=
  baseS ∪ ⋃ (β) (_ : β < α), added e β

lemma added_eq (e : CI → Set Pt × Set Pt) (α : CI) : added e α = stepA (before e α) (e α) :=
  WellFounded.fix_eq _ _ _

variable (e : CI → Set Pt × Set Pt)

lemma before_union_mono {α β : CI} (h : α ≤ β) :
    before e α ∪ added e α ⊆ before e β ∪ added e β := by
  rcases h.eq_or_lt with rfl | h
  · exact Subset.rfl
  · refine union_subset (union_subset ?_ ?_) ?_
    · exact subset_union_left.trans subset_union_left
    · refine iUnion₂_subset fun γ hγ P hP ↦ Or.inl (Or.inr ?_)
      exact mem_iUnion₂.2 ⟨γ, hγ.trans h, hP⟩
    · exact fun P hP ↦ Or.inl (Or.inr (mem_iUnion₂.2 ⟨α, h, hP⟩))

/-- A finite list of pieces from the stages in `D` comes from one stage. -/
lemma list_in_stage (D : Set CI) {p : List Piece} (hp : In (baseS ∪ ⋃ β ∈ D, added e β) p) :
    In baseS p ∨ ∃ β ∈ D, In (before e β ∪ added e β) p := by
  induction p with
  | nil => exact Or.inl in_nil
  | cons P p ih =>
    obtain ⟨hP, hp⟩ := in_cons.1 hp
    have hb : ∀ β, baseS ⊆ before e β ∪ added e β := fun β ↦
      subset_union_left.trans subset_union_left
    rcases hP with hP | hP
    · rcases ih hp with h | ⟨β, hβ, h⟩
      · exact Or.inl (in_cons.2 ⟨hP, h⟩)
      · exact Or.inr ⟨β, hβ, in_cons.2 ⟨hb β hP, h⟩⟩
    · obtain ⟨γ, hγ, hP⟩ := mem_iUnion₂.1 hP
      rcases ih hp with h | ⟨β, hβ, h⟩
      · exact Or.inr ⟨γ, hγ, in_cons.2 ⟨Or.inr hP, h.mono (hb γ)⟩⟩
      · rcases le_total γ β with hle | hle
        · exact Or.inr ⟨β, hβ, in_cons.2 ⟨before_union_mono e hle (Or.inr hP), h⟩⟩
        · exact Or.inr ⟨γ, hγ, in_cons.2 ⟨Or.inr hP, h.mono (before_union_mono e hle)⟩⟩

lemma stage_sys {β : CI} (h : Sys (before e β)) : Sys (before e β ∪ added e β) := by
  rw [added_eq]; exact stepA_sys h _

lemma union_props (D : Set CI) (h : ∀ β ∈ D, Sys (before e β)) :
    S0 (baseS ∪ ⋃ β ∈ D, added e β) ∧ (∀ P ∈ baseS ∪ ⋃ β ∈ D, added e β, Good P) ∧
      Dns (baseS ∪ ⋃ β ∈ D, added e β) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p p' u v w w' hp hp' h1 h2 h3 h4 h5 h6
    rcases list_in_stage e D (in_append.2 ⟨hp, hp'⟩) with hi | ⟨β, hβ, hi⟩
    · exact baseS_s0 p p' u v w w' (in_append.1 hi).1 (in_append.1 hi).2 h1 h2 h3 h4 h5 h6
    · exact (stage_sys e (h β hβ)).s0 p p' u v w w' (in_append.1 hi).1 (in_append.1 hi).2
        h1 h2 h3 h4 h5 h6
  · rintro P (hP | hP)
    · exact baseS_good P hP
    · obtain ⟨β, hβ, hP⟩ := mem_iUnion₂.1 hP
      exact (stage_sys e (h β hβ)).good P (Or.inr hP)
  · intro x y hxy
    obtain ⟨c, p, q, h1, h2, h3, h4, h5⟩ := baseS_dns x y hxy
    exact ⟨c, p, q, h1, h2, h3.mono subset_union_left, h4.mono subset_union_left, h5⟩

lemma before_sys (α : CI) : Sys (before e α) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    obtain ⟨h1, h2, h3⟩ := union_props e (Iio α) fun β hβ ↦ ih β hβ
    refine ⟨h1, h2, h3, ?_⟩
    have hle : Cardinal.mk (⋃ β : Iio α, added e β) < Cardinal.continuum := by
      calc Cardinal.mk (⋃ β : Iio α, added e β)
          ≤ Cardinal.mk (Iio α) * ⨆ β : Iio α, Cardinal.mk (added e β) := Cardinal.mk_iUnion_le _
        _ ≤ max (Cardinal.mk (Iio α)) Cardinal.aleph0 * max (Cardinal.mk (Iio α)) Cardinal.aleph0 :=
          mul_le_mul' (le_max_left _ _) (ciSup_le' fun β ↦ by
            have : (added e β).Finite := by rw [added_eq]; exact stepA_finite _ _
            exact this.mk_lt_aleph0.le.trans (le_max_right _ _))
        _ = max (Cardinal.mk (Iio α)) Cardinal.aleph0 := Cardinal.mul_eq_self (le_max_right _ _)
        _ < _ := max_lt (mk_Iio_CI α) Cardinal.aleph0_lt_continuum
    refine (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
      ((Cardinal.le_aleph0_iff_set_countable.2 baseS_countable).trans_lt
        Cardinal.aleph0_lt_continuum) ?_)
    convert hle using 3
    ext P; simp

/-- What the recursion delivers. -/
structure Final (S : Set Piece) : Prop where
  s0 : S0 S
  good : ∀ P ∈ S, Good P
  dns : Dns S
  tiled : ∀ I X : Set Pt, I ⊆ X → Tiled S I X

lemma Tiled.mono {S S' : Set Piece} (h : S ⊆ S') {I X : Set Pt} (ht : Tiled S I X) :
    Tiled S' I X := by
  obtain ⟨p₁, p₂, p₃, t₁, t₂, h1, h2, h3, h4⟩ := ht
  exact ⟨p₁, p₂, p₃, t₁, t₂, h1.mono h, h2.mono h, h3.mono h, h4⟩

lemma exists_enum : ∃ e : CI → Set Pt × Set Pt, Function.Surjective e := by
  have h1 : Cardinal.mk (Set Pt) = Cardinal.continuum := by
    rw [Cardinal.mk_set, Cardinal.mk_eq_aleph0]; rfl
  have h2 : Cardinal.mk (Set Pt × Set Pt) = Cardinal.continuum := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, h1, Cardinal.continuum_mul_self]
  obtain ⟨f⟩ := Cardinal.eq.1 (mk_CI.trans h2.symm)
  exact ⟨f, f.surjective⟩

/-- **The final system.** -/
theorem exists_final : ∃ S : Set Piece, Final S := by
  obtain ⟨e, he⟩ := exists_enum
  obtain ⟨h1, h2, h3⟩ := union_props e univ fun β _ ↦ before_sys e β
  refine ⟨_, h1, h2, h3, fun I X hIX ↦ ?_⟩
  obtain ⟨α, hα⟩ := he (I, X)
  have h4 := stepA_tiled (before_sys e α) (z := e α) (by rw [hα]; exact hIX)
  rw [← added_eq, hα] at h4
  refine h4.mono (union_subset (union_subset subset_union_left ?_) ?_)
  · exact iUnion₂_subset fun β _ P hP ↦ Or.inr (mem_iUnion₂.2 ⟨β, mem_univ _, hP⟩)
  · exact fun P hP ↦ Or.inr (mem_iUnion₂.2 ⟨α, mem_univ _, hP⟩)

end CyclicFlats
