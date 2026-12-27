import CyclicFlats.Chains
import CyclicFlats.Blocks

/-!
# The size function

`size T n X` measures `X` against `T`, for sets that differ from `T` by small sets: the difference
of the numbers of points before block `n`, corrected by the largest excess and the largest
deficiency of `X` in later blocks. The idea is taken from OpenAI's Lean proof (the functions
`fProbe` in `openai/math`); the version here has integer values.
-/

open Filter Set

namespace CyclicFlats

/-- The number of points of `X` before block `n`. -/
noncomputable def pre (X : Set Pt) (n : ℕ) : ℕ := ∑ m ∈ Finset.range n, cnt X m

/-- The scaled excess of `X` over `T` in block `m`. -/
noncomputable def ex (X T : Set Pt) (n m : ℕ) : ℕ := c n * (cnt X m - cnt T m) / N m

/-- The largest scaled excess of `X` over `T` in the blocks from `n` on. -/
noncomputable def up (X T : Set Pt) (n : ℕ) : ℕ := sSup {k | ∃ m, n ≤ m ∧ k = ex X T n m}

/-- The size of `X` measured against `T`. -/
noncomputable def size (T : Set Pt) (n : ℕ) (X : Set Pt) : ℤ :=
  (pre X n - pre T n : ℤ) + (up X T n - up T X n : ℤ)

lemma ex_eventually_zero {X T : Set Pt} (h : Small (X \ T)) (n : ℕ) :
    ∀ᶠ m in atTop, ex X T n m = 0 := by
  filter_upwards [h (c n + 1)] with m hm
  refine Nat.div_eq_of_lt ?_
  have h1 : cnt X m - cnt T m ≤ cnt (X \ T) m := by have := cnt_le_add_diff X T m; omega
  have h2 := N_pos m
  rcases Nat.eq_zero_or_pos (cnt X m - cnt T m) with h0 | h0
  · simpa [h0] using h2
  · nlinarith

lemma ex_bdd {X T : Set Pt} (h : Small (X \ T)) (n : ℕ) :
    BddAbove {k | ∃ m, n ≤ m ∧ k = ex X T n m} := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (ex_eventually_zero h n)
  refine ⟨∑ m ∈ Finset.range M, ex X T n m, ?_⟩
  rintro k ⟨m, -, rfl⟩
  by_cases hm : M ≤ m
  · rw [hM m hm]; exact Nat.zero_le _
  · exact Finset.single_le_sum (f := fun m ↦ ex X T n m) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.2 (not_le.1 hm))

lemma ex_le_up {X T : Set Pt} (h : Small (X \ T)) {n m : ℕ} (hm : n ≤ m) :
    ex X T n m ≤ up X T n := le_csSup (ex_bdd h n) ⟨m, hm, rfl⟩

lemma up_le {X T : Set Pt} {n k : ℕ} (h : ∀ m, n ≤ m → ex X T n m ≤ k) : up X T n ≤ k :=
  csSup_le' (by rintro _ ⟨m, hm, rfl⟩; exact h m hm)

lemma ex_mono {X X' T T' : Set Pt} (hX : X ⊆ X') (hT : T' ⊆ T) (n m : ℕ) :
    ex X T n m ≤ ex X' T' n m := by
  refine Nat.div_le_div_right (Nat.mul_le_mul_left _ ?_)
  have := cnt_mono hX m
  have := cnt_mono hT m
  omega

lemma up_mono {X X' T T' : Set Pt} (hX : X ⊆ X') (hT : T' ⊆ T) (h : Small (X' \ T')) (n : ℕ) :
    up X T n ≤ up X' T' n :=
  up_le fun m hm ↦ (ex_mono hX hT n m).trans (ex_le_up h hm)

lemma pre_mono {X Y : Set Pt} (h : X ⊆ Y) (n : ℕ) : pre X n ≤ pre Y n :=
  Finset.sum_le_sum fun m _ ↦ cnt_mono h m

lemma size_self (T : Set Pt) (n : ℕ) : size T n T = 0 := by simp [size]

lemma size_mono {T X Y : Set Pt} (h : X ⊆ Y) (hY : Small (Y \ T)) (hX : Small (T \ X)) (n : ℕ) :
    size T n X ≤ size T n Y := by
  have h1 := pre_mono h n
  have h2 := up_mono h (Subset.refl T) hY n
  have h3 := up_mono (Subset.refl T) h hX n
  unfold size
  omega

lemma ex_compl (X T : Set Pt) (n m : ℕ) : ex Xᶜ Tᶜ n m = ex T X n m := by
  unfold ex
  rw [cnt_compl, cnt_compl]
  have := cnt_le X m
  have := cnt_le T m
  congr 2
  omega

lemma size_compl (T X : Set Pt) (n : ℕ) : size Tᶜ n Xᶜ = - size T n X := by
  have h1 : ∀ X : Set Pt, (pre Xᶜ n : ℤ) = c n - pre X n := by
    intro X
    simp only [pre, c, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [cnt_compl, Nat.cast_sub (cnt_le X m)]
  have h2 : ∀ X T : Set Pt, up Xᶜ Tᶜ n = up T X n := by
    intro X T; simp only [up, ex_compl]
  simp only [size, h1, h2]
  ring

lemma pre_insert {X : Set Pt} {y : Pt} (hy : y ∉ X) (n : ℕ) :
    pre (insert y X) n = pre X n + if y.1 < n then 1 else 0 := by
  simp only [pre, cnt_insert hy, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_range]

lemma up_congr {X X' T T' : Set Pt} {n : ℕ}
    (h : ∀ m, n ≤ m → ex X T n m = ex X' T' n m) : up X T n = up X' T' n := by
  unfold up
  congr 1
  ext k
  exact exists_congr fun m ↦ and_congr_right fun hm ↦ by rw [h m hm]

lemma size_insert_of_lt {T X : Set Pt} {y : Pt} (hy : y ∉ X) {n : ℕ} (hn : y.1 < n) :
    size T n (insert y X) = size T n X + 1 := by
  have h : ∀ m, n ≤ m → cnt (insert y X) m = cnt X m := fun m hm ↦ by
    rw [cnt_insert hy, ite_eq_right (by omega), add_zero]
  have h1 : up (insert y X) T n = up X T n := up_congr fun m hm ↦ by simp only [ex, h m hm]
  have h2 : up T (insert y X) n = up T X n := up_congr fun m hm ↦ by simp only [ex, h m hm]
  unfold size
  rw [h1, h2, pre_insert hy, ite_eq_left hn]
  push_cast; ring

lemma size_insert_le {T X : Set Pt} {y : Pt} (hy : y ∉ X) (h1 : Small (X \ T))
    (h2 : Small (T \ X)) (n : ℕ) : size T n (insert y X) ≤ size T n X + 1 := by
  by_cases hn : y.1 < n
  · exact (size_insert_of_lt hy hn).le
  have h3 : Small (T \ insert y X) := h2.mono (sdiff_subset_sdiff_right (subset_insert _ _))
  have hc : ∀ m, m ≠ y.1 → cnt (insert y X) m = cnt X m := fun m hm ↦ by
    rw [cnt_insert hy, ite_eq_right (Ne.symm hm), add_zero]
  have hj : cnt (insert y X) y.1 = cnt X y.1 + 1 := by rw [cnt_insert hy, ite_eq_left rfl]
  have hcN : c n ≤ N y.1 := c_le_N (not_lt.1 hn)
  have hdiv : ∀ a, c n * (a + 1) / N y.1 ≤ c n * a / N y.1 + 1 := fun a ↦ by
    calc c n * (a + 1) / N y.1 ≤ (c n * a + N y.1) / N y.1 :=
          Nat.div_le_div_right (by rw [mul_add, mul_one]; omega)
      _ = _ := Nat.add_div_right _ (N_pos _)
  have key : up (insert y X) T n + up T X n ≤ up X T n + up T (insert y X) n + 1 := by
    by_cases hle : cnt T y.1 ≤ cnt X y.1
    · -- the deficiency does not change
      have h4 : up T X n = up T (insert y X) n := up_congr fun m _ ↦ by
        by_cases hm : m = y.1
        · subst hm
          have e1 : cnt T y.1 - cnt X y.1 = 0 := by omega
          have e2 : cnt T y.1 - (cnt X y.1 + 1) = 0 := by omega
          simp only [ex, hj, e1, e2]
        · simp only [ex, hc m hm]
      have h5 : up (insert y X) T n ≤ up X T n + 1 := up_le fun m hm ↦ by
        by_cases hm' : m = y.1
        · subst hm'
          have e : cnt X y.1 + 1 - cnt T y.1 = (cnt X y.1 - cnt T y.1) + 1 := by omega
          have := ex_le_up h1 hm
          simp only [ex, hj, e] at this ⊢
          exact (hdiv _).trans (by omega)
        · have := ex_le_up h1 hm
          simp only [ex, hc m hm'] at this ⊢
          omega
      omega
    · -- the excess does not change
      have h4 : up (insert y X) T n = up X T n := up_congr fun m _ ↦ by
        by_cases hm : m = y.1
        · subst hm
          have e1 : cnt X y.1 - cnt T y.1 = 0 := by omega
          have e2 : cnt X y.1 + 1 - cnt T y.1 = 0 := by omega
          simp only [ex, hj, e1, e2]
        · simp only [ex, hc m hm]
      have h5 : up T X n ≤ up T (insert y X) n + 1 := up_le fun m hm ↦ by
        by_cases hm' : m = y.1
        · subst hm'
          have e : cnt T y.1 - cnt X y.1 = (cnt T y.1 - (cnt X y.1 + 1)) + 1 := by omega
          have := ex_le_up h3 hm
          simp only [ex, hj, e] at this ⊢
          exact (hdiv _).trans (by omega)
        · have := ex_le_up h3 hm
          simp only [ex, hc m hm'] at this ⊢
          omega
      omega
  unfold size
  rw [pre_insert hy, ite_eq_right hn]
  omega

/-- The size function has the properties needed for the interpolation. -/
lemma sizeOn {T I Y : Set Pt} (hI : Small (T \ I)) (hY : Small (Y \ T)) : SizeOn (size T) I Y where
  mono n A B hA hAB hB := size_mono hAB (hY.mono (sdiff_subset_sdiff_left hB))
    (hI.mono (sdiff_subset_sdiff_right hA)) n
  one n A y hA hy := by
    by_cases h : y ∈ A
    · rw [insert_eq_of_mem h]; omega
    · exact size_insert_le h (hY.mono (sdiff_subset_sdiff_left ((subset_insert _ _).trans hy)))
        (hI.mono (sdiff_subset_sdiff_right hA)) n
  shift A y _ _ hyA := by
    filter_upwards [eventually_gt_atTop y.1] with n hn using size_insert_of_lt hyA hn
  loc n := by
    obtain ⟨M, hM⟩ := eventually_atTop.1
      ((ex_eventually_zero hY n).and (ex_eventually_zero hI n))
    refine ⟨{x | x.1 < max n M}, ?_, fun A B hA hAY hB hBY h ↦ ?_⟩
    · have : {x : Pt | x.1 < max n M} = ⋃ m ∈ Finset.range (max n M), range (Sigma.mk m) := by
        ext ⟨m, x⟩
        simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, mem_range, exists_prop]
        refine ⟨fun hm ↦ ⟨m, hm, x, rfl⟩, ?_⟩
        rintro ⟨m', hm', x', hx'⟩
        have h0 : m' = m := congrArg Sigma.fst hx'
        exact h0 ▸ hm'
      rw [this]
      exact (Finset.range _).finite_toSet.biUnion fun m _ ↦ finite_range _
    · have hcnt : ∀ m, m < max n M → cnt A m = cnt B m := fun m hm ↦ cnt_congr fun x ↦ by
        have := Set.ext_iff.1 h ⟨m, x⟩
        simpa [show m < n ∨ m < M from lt_max_iff.1 hm] using this
      have hpre : pre A n = pre B n := Finset.sum_congr rfl fun m hm ↦
        hcnt m (lt_max_of_lt_left (Finset.mem_range.1 hm))
      have hzero : ∀ m, M ≤ m → ∀ Z, I ⊆ Z → Z ⊆ Y → ex Z T n m = 0 ∧ ex T Z n m = 0 := by
        intro m hm Z h1 h2
        have h3 := ex_mono h2 (Subset.refl T) n m
        have h4 := ex_mono (Subset.refl T) h1 n m
        rw [(hM m hm).1] at h3
        rw [(hM m hm).2] at h4
        exact ⟨by omega, by omega⟩
      have h1 : up A T n = up B T n := up_congr fun m _ ↦ by
        by_cases hm : M ≤ m
        · rw [(hzero m hm A hA hAY).1, (hzero m hm B hB hBY).1]
        · simp only [ex, hcnt m (lt_max_of_lt_right (not_le.1 hm))]
      have h2 : up T A n = up T B n := up_congr fun m _ ↦ by
        by_cases hm : M ≤ m
        · rw [(hzero m hm A hA hAY).2, (hzero m hm B hB hBY).2]
        · simp only [ex, hcnt m (lt_max_of_lt_right (not_le.1 hm))]
      simp only [size, hpre, h1, h2]

lemma sub_up {X T : Set Pt} (h : Small (X \ T)) : Sub fun n ↦ up X T n := fun k ↦ by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h k)
  filter_upwards [eventually_ge_atTop M] with n hn
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [mul_comm, ← Nat.le_div_iff_mul_le hk]
  refine up_le fun m hm ↦ ?_
  rw [Nat.le_div_iff_mul_le hk]
  have h1 : cnt X m - cnt T m ≤ cnt (X \ T) m := by have := cnt_le_add_diff X T m; omega
  have h2 := hM m (hn.trans hm)
  calc ex X T n m * k ≤ c n * (cnt X m - cnt T m) * k / N m := by
        rw [Nat.le_div_iff_mul_le (N_pos m), ex, mul_right_comm]
        exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ ≤ c n * N m / N m := Nat.div_le_div_right (by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by nlinarith))
    _ = c n := Nat.mul_div_cancel _ (N_pos m)

lemma sub_pre {X T : Set Pt} (h1 : Small (X \ T)) (h2 : Small (T \ X)) :
    Sub fun n ↦ (pre X n - pre T n : ℤ).natAbs := by
  refine ((sub_sum h1).add (sub_sum h2)).mono fun n ↦ ?_
  have h3 : pre X n ≤ pre T n + ∑ m ∈ Finset.range n, cnt (X \ T) m := by
    rw [pre, pre, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun m _ ↦ cnt_le_add_diff X T m
  have h4 : pre T n ≤ pre X n + ∑ m ∈ Finset.range n, cnt (T \ X) m := by
    rw [pre, pre, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun m _ ↦ cnt_le_add_diff T X m
  omega

lemma sub_size {X T : Set Pt} (h1 : Small (X \ T)) (h2 : Small (T \ X)) :
    Sub fun n ↦ (size T n X).natAbs := by
  refine ((sub_pre h1 h2).add ((sub_up h1).add (sub_up h2))).mono fun n ↦ ?_
  unfold size
  omega

/-- **Large gaps, upwards.** If `Y \ I` is not small, there is a set between `I` and `Y`, equal to
`T` up to small sets, whose size exceeds a given negligible function. -/
theorem exists_large {T I Y : Set Pt} (hIY : I ⊆ Y) (h1 : Small (I \ T)) (h2 : Small (T \ I))
    (hgap : ¬ Small (Y \ I)) {h : ℕ → ℕ} (hh : Sub h) :
    ∃ B, I ⊆ B ∧ B ⊆ Y ∧ Small (B \ T) ∧ Small (T \ B) ∧
      ∀ᶠ n in atTop, (h n : ℤ) ≤ size T n B := by
  classical
  obtain ⟨k₀, hk₀⟩ := not_small hgap
  set r : ℕ → ℕ := fun n ↦ h n + ((pre I n - pre T n : ℤ).natAbs + up T I n) with hr
  have hrs : Sub r := hh.add ((sub_pre h1 h2).add (sub_up h2))
  -- the conditions on a late block, for density `1/j`
  have hev : ∀ j, ∀ᶠ n in atTop, 4 * j * r n ≤ c n ∧ 4 * j * cnt (T \ I) n ≤ N n ∧ 4 * j ≤ N n := by
    intro j
    filter_upwards [hrs (4 * j), h2 (4 * j), eventually_ge_atTop (4 * j)] with n a1 a2 a3
    exact ⟨a1, a2, a3.trans ((le_c n).trans (c_le_N le_rfl))⟩
  choose thr hthr using fun j ↦ eventually_atTop.1 (hev j)
  obtain ⟨φ, hφ, hφP⟩ := extraction_forall_of_frequently (P := fun j m ↦
      N m < k₀ * cnt (Y \ I) m ∧ thr j ≤ m ∧ thr (j + 1) ≤ m) fun j ↦
    hk₀.and_eventually ((eventually_ge_atTop _).and (eventually_ge_atTop _))
  -- the points to add
  have hS : ∀ j, ∃ S : Set (Blk (φ j)), k₀ < j →
      S ⊆ {x | (⟨φ j, x⟩ : Pt) ∈ Y \ I} ∧ S.ncard = N (φ j) / j := by
    intro j
    by_cases hj : k₀ < j
    · have hle : N (φ j) / j ≤ {x : Blk (φ j) | (⟨φ j, x⟩ : Pt) ∈ Y \ I}.ncard := by
        have h3 := (hφP j).1
        change _ ≤ cnt (Y \ I) (φ j)
        refine Nat.div_le_of_le_mul ?_
        nlinarith
      obtain ⟨S, hS1, hS2⟩ := Set.exists_subset_card_eq hle
      exact ⟨S, fun _ ↦ ⟨hS1, hS2⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hj⟩
  choose S hS using hS
  set P : Set Pt := {x | ∃ j, k₀ < j ∧ ∃ y ∈ S j, x = ⟨φ j, y⟩} with hP
  have hPYI : P ⊆ Y \ I := by
    rintro _ ⟨j, hj, y, hy, rfl⟩; exact (hS j hj).1 hy
  have hPcnt : ∀ j, k₀ < j → cnt P (φ j) = N (φ j) / j := by
    intro j hj
    rw [← (hS j hj).2]
    unfold cnt
    congr 1
    ext y
    constructor
    · rintro ⟨j', hj', y', hy', he⟩
      have : j = j' := hφ.injective (congrArg Sigma.fst he)
      subst this
      have : y = y' := by simpa using he
      rwa [this]
    · intro hy; exact ⟨j, hj, y, hy, rfl⟩
  have hPsmall : Small P := by
    intro k
    filter_upwards [eventually_ge_atTop (φ (k + k₀))] with m hm
    by_cases hne : ∃ j, k₀ < j ∧ φ j = m
    · obtain ⟨j, hj, rfl⟩ := hne
      rw [hPcnt j hj]
      have : k + k₀ ≤ j := hφ.le_iff_le.1 hm
      exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.mul_div_le _ _)
    · have : cnt P m = 0 := by
        unfold cnt
        rw [ncard_eq_zero (toFinite _)]
        ext y
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨j, hj, y', -, he⟩
        exact hne ⟨j, hj, (congrArg Sigma.fst he).symm⟩
      simp [this]
  have hBT : Small ((I ∪ P) \ T) := (h1.union hPsmall).mono fun x hx ↦
    hx.1.imp (fun h ↦ ⟨h, hx.2⟩) id
  refine ⟨I ∪ P, subset_union_left, union_subset hIY (hPYI.trans sdiff_subset), hBT,
    h2.mono (sdiff_subset_sdiff_right subset_union_left), ?_⟩
  filter_upwards [eventually_gt_atTop (φ (k₀ + 1))] with n hn
  -- the block that lifts the value at `n`
  have hex : ∃ j, n ≤ φ j := ⟨n, hφ.id_le n⟩
  set j := Nat.find hex with hjdef
  have hj1 : n ≤ φ j := Nat.find_spec hex
  have hj2 : k₀ + 1 < j := by
    by_contra hcon
    exact absurd (hj1.trans (hφ.monotone (not_lt.1 hcon))) (not_le.2 hn)
  have hj3 : φ (j - 1) < n := by
    by_contra hcon
    exact Nat.find_min hex (m := j - 1) (by omega) (not_lt.1 hcon)
  have a1 : 4 * j * r n ≤ c n := by
    have h3 := (hφP (j - 1)).2.2
    rw [show j - 1 + 1 = j by omega] at h3
    exact (hthr j n (h3.trans hj3.le)).1
  obtain ⟨-, a2, a3⟩ := hthr j (φ j) (hφP j).2.1
  have hcntB : cnt I (φ j) + N (φ j) / j ≤ cnt (I ∪ P) (φ j) := by
    rw [← hPcnt j (by omega)]
    have hd : cnt (I ∪ P) (φ j) = cnt I (φ j) + cnt P (φ j) := by
      refine ncard_union_eq (s := {x : Blk (φ j) | (⟨φ j, x⟩ : Pt) ∈ I})
        (t := {x : Blk (φ j) | (⟨φ j, x⟩ : Pt) ∈ P}) ?_
      rw [Set.disjoint_left]
      exact fun x hx hx' ↦ (hPYI hx').2 hx
    omega
  have hcntT := cnt_le_add_diff T I (φ j)
  set x := cnt (I ∪ P) (φ j) - cnt T (φ j) with hx
  have hx1 : N (φ j) / j ≤ x + cnt (T \ I) (φ j) := by omega
  have hx2 : N (φ j) ≤ j * (N (φ j) / j + 1) := (Nat.lt_mul_div_succ _ (by omega)).le
  have hx3 : N (φ j) ≤ 2 * j * x := by nlinarith
  have hup : r n ≤ up (I ∪ P) T n := by
    refine le_trans ?_ (ex_le_up hBT hj1)
    rw [ex, ← hx, Nat.le_div_iff_mul_le (N_pos _)]
    calc r n * N (φ j) ≤ r n * (2 * j * x) := Nat.mul_le_mul_left _ hx3
      _ = (2 * j * r n) * x := by ring
      _ ≤ c n * x := Nat.mul_le_mul_right _ (by nlinarith)
  have hp := pre_mono (subset_union_left (s := I) (t := P)) n
  have hd := up_mono (Subset.refl T) (subset_union_left (s := I) (t := P)) h2 n
  simp only [hr] at hup
  unfold size
  omega

/-- **Large gaps, downwards.** -/
theorem exists_deep {T I Y : Set Pt} (hIY : I ⊆ Y) (h1 : Small (Y \ T)) (h2 : Small (T \ Y))
    (hgap : ¬ Small (Y \ I)) {h : ℕ → ℕ} (hh : Sub h) :
    ∃ B, I ⊆ B ∧ B ⊆ Y ∧ Small (B \ T) ∧ Small (T \ B) ∧
      ∀ᶠ n in atTop, size T n B ≤ -(h n : ℤ) := by
  have hd : ∀ A B : Set Pt, Aᶜ \ Bᶜ = B \ A := fun A B ↦ by
    ext x; simp only [Set.mem_sdiff, mem_compl_iff]; tauto
  obtain ⟨B, b1, b2, b3, b4, b5⟩ := exists_large (T := Tᶜ) (compl_subset_compl.2 hIY)
    (by rwa [hd]) (by rwa [hd]) (by rwa [hd]) hh
  refine ⟨Bᶜ, subset_compl_comm.1 b2, compl_subset_comm.1 b1, ?_, ?_, ?_⟩
  · rw [← hd, compl_compl]; exact b4
  · rw [← hd, compl_compl]; exact b3
  · filter_upwards [b5] with n hn
    have := size_compl Tᶜ B n
    rw [compl_compl] at this
    omega

end CyclicFlats
