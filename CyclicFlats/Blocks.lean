import Mathlib

/-!
# The ground set and small sets

The ground set is the disjoint union of the finite blocks
`Blk m = {0, …, 2^m - 1} × {functions {0,1}^m → {0,1}}`. A set is *small* if its density in the
`m`-th block tends to `0`. This ideal is the one used in OpenAI's Lean proof that self-dual uniform
matroids exist on a countable set (repository `openai/math`), with the first factor added.
-/

open Filter Set

namespace CyclicFlats

/-- The `m`-th block. -/
abbrev Blk (m : ℕ) : Type := Fin (2 ^ m) × ((Fin m → Bool) → Bool)

/-- The ground set. -/
abbrev Pt : Type := Σ m, Blk m

/-- The number of points of a block. -/
def N (m : ℕ) : ℕ := 2 ^ m * 2 ^ 2 ^ m

/-- The number of points before the `n`-th block. -/
def c (n : ℕ) : ℕ := ∑ m ∈ Finset.range n, N m

/-- The number of points of `X` in the `m`-th block. -/
noncomputable def cnt (X : Set Pt) (m : ℕ) : ℕ := {x : Blk m | (⟨m, x⟩ : Pt) ∈ X}.ncard

lemma card_blk (m : ℕ) : Nat.card (Blk m) = N m := by
  simp [N, Nat.card_eq_fintype_card, Fintype.card_prod]

lemma N_pos (m : ℕ) : 0 < N m := by unfold N; positivity

lemma c_succ (n : ℕ) : c (n + 1) = c n + N n := Finset.sum_range_succ _ _

lemma c_le_N {n m : ℕ} (h : n ≤ m) : c n ≤ N m := by
  have h1 : ∀ n, c n ≤ N n := by
    intro n
    induction n with
    | zero => simp [c]
    | succ n ih =>
      rw [c_succ]
      have : 2 * N n ≤ N (n + 1) := by
        unfold N
        have : 2 ^ 2 ^ n ≤ 2 ^ 2 ^ (n + 1) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
        calc 2 * (2 ^ n * 2 ^ 2 ^ n) = 2 ^ (n + 1) * 2 ^ 2 ^ n := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ this
      omega
  have h2 : N n ≤ N m := by
    unfold N
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h)
      (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h))
  exact (h1 n).trans h2

lemma le_c (n : ℕ) : n ≤ c n := by
  induction n with
  | zero => simp
  | succ n ih => rw [c_succ]; have := N_pos n; omega

lemma c_mono : Monotone c := monotone_nat_of_le_succ fun n ↦ by rw [c_succ]; omega

lemma cnt_mono {X Y : Set Pt} (h : X ⊆ Y) (m : ℕ) : cnt X m ≤ cnt Y m :=
  ncard_le_ncard (fun _ hx ↦ h hx) (toFinite _)

lemma cnt_le (X : Set Pt) (m : ℕ) : cnt X m ≤ N m := by
  rw [← card_blk]; exact ncard_le_card _

lemma cnt_union_le (X Y : Set Pt) (m : ℕ) : cnt (X ∪ Y) m ≤ cnt X m + cnt Y m :=
  ncard_union_le {x : Blk m | (⟨m, x⟩ : Pt) ∈ X} {x : Blk m | (⟨m, x⟩ : Pt) ∈ Y}

lemma cnt_le_add_diff (X Y : Set Pt) (m : ℕ) : cnt X m ≤ cnt Y m + cnt (X \ Y) m := by
  refine (cnt_mono (fun x hx ↦ ?_) m).trans (cnt_union_le Y (X \ Y) m)
  by_cases h : x ∈ Y
  exacts [Or.inl h, Or.inr ⟨hx, h⟩]

lemma cnt_compl (X : Set Pt) (m : ℕ) : cnt Xᶜ m = N m - cnt X m := by
  rw [← card_blk]
  exact ncard_compl {x : Blk m | (⟨m, x⟩ : Pt) ∈ X} (toFinite _)

lemma cnt_insert {X : Set Pt} {y : Pt} (hy : y ∉ X) (m : ℕ) :
    cnt (insert y X) m = cnt X m + if y.1 = m then 1 else 0 := by
  obtain ⟨j, y⟩ := y
  split_ifs with h
  · subst h
    have : {x : Blk j | (⟨j, x⟩ : Pt) ∈ insert ⟨j, y⟩ X} =
        insert y {x : Blk j | (⟨j, x⟩ : Pt) ∈ X} := by
      ext x; simp [mem_insert_iff]
    unfold cnt
    rw [this, ncard_insert_of_notMem (s := {x : Blk j | (⟨j, x⟩ : Pt) ∈ X}) hy (toFinite _)]
  · unfold cnt
    congr 1
    ext x
    simp only [mem_insert_iff, mem_ofPred_eq]
    refine ⟨fun hx ↦ hx.resolve_left fun he ↦ h ?_, Or.inr⟩
    exact (congrArg Sigma.fst he).symm

lemma cnt_congr {X Y : Set Pt} {m : ℕ} (h : ∀ x : Blk m, (⟨m, x⟩ : Pt) ∈ X ↔ (⟨m, x⟩ : Pt) ∈ Y) :
    cnt X m = cnt Y m := by
  unfold cnt; congr 1; ext x; exact h x

/-- A set is small if its density in the `m`-th block tends to `0`. -/
def Small (X : Set Pt) : Prop := ∀ k : ℕ, ∀ᶠ m in atTop, k * cnt X m ≤ N m

lemma Small.mono {X Y : Set Pt} (hY : Small Y) (h : X ⊆ Y) : Small X := fun k ↦
  (hY k).mono fun m hm ↦ (Nat.mul_le_mul_left k (cnt_mono h m)).trans hm

lemma Small.union {X Y : Set Pt} (hX : Small X) (hY : Small Y) : Small (X ∪ Y) := fun k ↦ by
  filter_upwards [hX (2 * k), hY (2 * k)] with m h1 h2
  have := Nat.mul_le_mul_left k (cnt_union_le X Y m)
  nlinarith

lemma small_empty : Small ∅ := fun k ↦ Eventually.of_forall fun m ↦ by simp [cnt]

lemma small_singleton (y : Pt) : Small {y} := fun k ↦ by
  filter_upwards [eventually_gt_atTop y.1] with m hm
  have h : cnt {y} m = 0 := by
    have := cnt_insert (X := ∅) (y := y) (by simp) m
    simpa [cnt, hm.ne] using this
  simp [h]

lemma small_of_finite {X : Set Pt} (hX : X.Finite) : Small X := by
  induction X, hX using Set.Finite.induction_on with
  | empty => exact small_empty
  | insert _ _ ih => rw [insert_eq]; exact (small_singleton _).union ih

lemma small_biUnion {ι : Type*} (Q : Finset ι) (S : ι → Set Pt) (h : ∀ i ∈ Q, Small (S i)) :
    Small (⋃ i ∈ Q, S i) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simpa using small_empty
  | insert a Q _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self _ _)).union
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

lemma not_small {X : Set Pt} (h : ¬ Small X) : ∃ k, ∃ᶠ m in atTop, N m < k * cnt X m := by
  simp only [Small, not_forall] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, fun h ↦ hk (h.mono fun m hm ↦ not_lt.1 hm)⟩

/-- A function that is negligible against `c`. -/
def Sub (h : ℕ → ℕ) : Prop := ∀ k, ∀ᶠ n in atTop, k * h n ≤ c n

lemma Sub.mono {h h' : ℕ → ℕ} (hh : Sub h) (hle : ∀ n, h' n ≤ h n) : Sub h' := fun k ↦
  (hh k).mono fun n hn ↦ (Nat.mul_le_mul_left k (hle n)).trans hn

lemma Sub.add {h h' : ℕ → ℕ} (hh : Sub h) (hh' : Sub h') : Sub fun n ↦ h n + h' n := fun k ↦ by
  filter_upwards [hh (2 * k), hh' (2 * k)] with n h1 h2
  nlinarith

lemma sub_const (a : ℕ) : Sub fun _ ↦ a := fun k ↦ by
  filter_upwards [eventually_ge_atTop (k * a)] with n hn using hn.trans (le_c n)

lemma two_mul_sq_le_c : ∀ᶠ n in atTop, n * n ≤ c n := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [c_succ]
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : 2 ^ n ≤ 2 ^ 2 ^ n := Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le
  have : (n + 1) * (n + 1) ≤ N n := Nat.mul_le_mul h1 (h1.trans h2)
  omega

lemma sub_id : Sub fun n ↦ n := fun k ↦ by
  filter_upwards [two_mul_sq_le_c, eventually_ge_atTop k] with n h1 h2
  exact (Nat.mul_le_mul_right n h2).trans h1

/-- Sums over blocks of negligible counts are negligible. -/
lemma sub_sum {f : ℕ → ℕ} (hf : ∀ k, ∀ᶠ m in atTop, k * f m ≤ N m) :
    Sub fun n ↦ ∑ m ∈ Finset.range n, f m := fun k ↦ by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hf (2 * k))
  filter_upwards [sub_const (∑ m ∈ Finset.range M, f m) (2 * k), eventually_ge_atTop M]
    with n h1 h2
  have h3 : 2 * k * ∑ m ∈ Finset.Ico M n, f m ≤ c n := by
    rw [Finset.mul_sum]
    calc ∑ m ∈ Finset.Ico M n, 2 * k * f m ≤ ∑ m ∈ Finset.Ico M n, N m :=
          Finset.sum_le_sum fun m hm ↦ hM m (Finset.mem_Ico.1 hm).1
      _ ≤ c n := Finset.sum_le_sum_of_subset fun m hm ↦
          Finset.mem_range.2 (Finset.mem_Ico.1 hm).2
  have h4 := Finset.sum_range_add_sum_Ico f h2
  rw [← h4]
  nlinarith

end CyclicFlats
