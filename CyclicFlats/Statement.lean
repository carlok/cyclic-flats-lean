import Mathlib

/-! The question, stated for Mathlib's matroids, and tests of the definitions on small ones.
`IsCyclicFlat` is worded as in `apnelson1/Matroid`: a flat that is a union of circuits. -/

open Set

namespace CyclicFlats

variable {α : Type*}

/-- A flat that is a union of circuits. -/
structure IsCyclicFlat (M : Matroid α) (F : Set α) : Prop where
  isFlat : M.IsFlat F
  cyclic : ∀ e ∈ F, ∃ C, M.IsCircuit C ∧ C ⊆ F ∧ e ∈ C

/-- `L` is, as an ordered set, the family of cyclic flats of `M` under inclusion. -/
def Realises (M : Matroid α) (L : Type*) [LE L] : Prop :=
  Nonempty ({F : Set α // IsCyclicFlat M F} ≃o L)

/-- The target: some matroid has the interval `[0,1]` as its lattice of cyclic flats. -/
def IntervalRealised : Prop :=
  ∃ (α : Type) (M : Matroid α), Realises M (Icc (0 : ℝ) 1)

/-! ### Tests -/

/-- In the free matroid only the empty set is a cyclic flat. -/
example (E F : Set α) : IsCyclicFlat (Matroid.freeOn E) F ↔ F = ∅ := by
  constructor
  · rintro ⟨hF, hc⟩
    by_contra hne
    obtain ⟨e, he⟩ := Set.ne_empty_iff_nonempty.1 hne
    obtain ⟨C, hC, -, -⟩ := hc e he
    exact hC.not_indep (by simpa using hC.subset_ground)
  · rintro rfl
    refine ⟨?_, by simp⟩
    rw [Matroid.isFlat_iff_closure_eq, Matroid.closure_empty]
    simp [Matroid.loops, Matroid.freeOn_closure_eq]

/-- If every element is a loop, only the whole ground set is a cyclic flat. -/
theorem loopy_iff (E F : Set α) : IsCyclicFlat (Matroid.loopyOn E) F ↔ F = E := by
  constructor
  · rintro ⟨hF, -⟩
    rw [Matroid.isFlat_iff_closure_eq] at hF
    simpa using hF.symm
  · rintro rfl
    refine ⟨by simp [Matroid.isFlat_iff_closure_eq], fun e he ↦ ⟨{e}, ?_, by simpa using he, rfl⟩⟩
    rw [Matroid.singleton_isCircuit, Matroid.isLoop_iff, Matroid.loops, Matroid.loopyOn_closure_eq]
    exact he

/-- So the one-point lattice is realised. -/
example (E : Set α) : Realises (Matroid.loopyOn E) Unit :=
  ⟨{ toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨E, (loopy_iff E E).2 rfl⟩,
     left_inv := fun F ↦ Subtype.ext ((loopy_iff E F.1).1 F.2).symm,
     right_inv := fun _ ↦ rfl,
     map_rel_iff' := by
       intro F G
       have h1 := (loopy_iff E F.1).1 F.2
       have h2 := (loopy_iff E G.1).1 G.2
       simp [← Subtype.coe_le_coe, h1, h2] }⟩

/-- The closure of a circuit is a cyclic flat. -/
theorem isCyclicFlat_closure (M : Matroid α) {C : Set α} (hC : M.IsCircuit C) :
    IsCyclicFlat M (M.closure C) := by
  refine ⟨M.isFlat_closure C, fun e he ↦ ?_⟩
  by_cases heC : e ∈ C
  · exact ⟨C, hC, M.subset_closure C hC.subset_ground, heC⟩
  obtain ⟨D, hDC, hD, heD⟩ := (Matroid.mem_closure_iff_exists_isCircuit heC).1 he
  exact ⟨D, hD, hDC.trans (insert_subset he (M.subset_closure C hC.subset_ground)), heD⟩

/-- Lemma 1 of the notes: a fundamental circuit is all of the base inside its closure, and one
more element. -/
theorem fundCircuit_eq (M : Matroid α) {B : Set α} (hB : M.IsBase B) {e : α} (he : e ∈ M.E)
    (heB : e ∉ B) :
    M.fundCircuit e B = insert e (B ∩ M.closure (M.fundCircuit e B)) := by
  set C := M.fundCircuit e B with hCdef
  have hC : M.IsCircuit C := hB.fundCircuit_isCircuit he heB
  have heC : e ∈ C := M.mem_fundCircuit e B
  have hsub : C ⊆ insert e B := M.fundCircuit_subset_insert e B
  have hcl : M.closure (C \ {e}) = M.closure C := hC.closure_sdiff_singleton_eq e
  have hCB : C \ {e} ⊆ B := by
    rintro x ⟨hx, hxe⟩
    exact (hsub hx).resolve_left hxe
  apply Subset.antisymm
  · intro x hx
    rcases hsub hx with rfl | hxB
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨hxB, M.subset_closure C hC.subset_ground hx⟩
  · refine insert_subset heC ?_
    rintro x ⟨hxB, hxcl⟩
    by_contra hxC
    rw [← hcl] at hxcl
    have : x ∈ M.closure (B \ {x}) :=
      M.closure_subset_closure
        (show C \ {e} ⊆ B \ {x} from fun y hy ↦ ⟨hCB hy, fun h ↦ hxC (h ▸ hy.1)⟩) hxcl
    exact hB.indep.notMem_closure_sdiff_of_mem hxB this

end CyclicFlats

#print axioms CyclicFlats.fundCircuit_eq
