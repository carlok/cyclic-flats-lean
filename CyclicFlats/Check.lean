import CyclicFlats.Final

/-!
# The theorem in Mathlib's own terms

The same statement with every definition of this library unfolded: only Mathlib notions appear.
-/

namespace CyclicFlats

/-- Some matroid on a countable set has the property that its cyclic flats (the flats that are
unions of circuits), ordered by inclusion, are order isomorphic to the real interval `[0, 1]`. -/
theorem exists_matroid_cyclicFlats_orderIso_Icc :
    ∃ (α : Type) (_ : Countable α) (M : Matroid α), Nonempty
      ({F : Set α // M.IsFlat F ∧ ∀ e ∈ F, ∃ C, M.IsCircuit C ∧ C ⊆ F ∧ e ∈ C} ≃o
        Set.Icc (0 : ℝ) 1) := by
  obtain ⟨S, hS⟩ := exists_final
  obtain ⟨f⟩ := realises_mat hS
  have h : ∀ F, ((mat hS).IsFlat F ∧ ∀ e ∈ F, ∃ C, (mat hS).IsCircuit C ∧ C ⊆ F ∧ e ∈ C) ↔
      IsCyclicFlat (mat hS) F := fun F ↦ ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩
  exact ⟨Pt, inferInstance, mat hS, ⟨{
    toEquiv := (Equiv.subtypeEquivRight h).trans f.toEquiv
    map_rel_iff' := fun {a b} ↦ f.map_rel_iff (a := ⟨a.1, (h _).1 a.2⟩)
      (b := ⟨b.1, (h _).1 b.2⟩) }⟩⟩

#print axioms exists_matroid_cyclicFlats_orderIso_Icc

end CyclicFlats
