import Mathlib

/-!
# Sums along increasing chains of indices

For a list `[g₁, …, g_k]` of functions `ℕ → ℤ`, the *value* of the list is the limit, as `M → ∞`,
of the infimum of `g₁ n₁ + … + g_k n_k` over all chains `M ≤ n₁ ≤ … ≤ n_k`.
`Le L z` says that the value is at most `z`. This replaces the "runs" of the paper proof.
-/

open Filter Set

namespace CyclicFlats

/-- There is a chain `M ≤ n₁ ≤ … ≤ n_k ≤ n` along which the sum is at most `z`. -/
def Low : List (ℕ → ℤ) → ℕ → ℕ → ℤ → Prop
  | [], M, n, z => M ≤ n ∧ 0 ≤ z
  | g :: L, M, n, z => ∃ m, M ≤ m ∧ Low L m n (z - g m)

/-- The value of the list is at most `z`. -/
def Le (L : List (ℕ → ℤ)) (z : ℤ) : Prop := ∀ M, ∃ n, Low L M n z

lemma Low.le {L : List (ℕ → ℤ)} {M n : ℕ} {z : ℤ} (h : Low L M n z) : M ≤ n := by
  induction L generalizing M z with
  | nil => exact h.1
  | cons g L ih => obtain ⟨m, hm, h⟩ := h; exact hm.trans (ih h)

lemma Low.mono {L : List (ℕ → ℤ)} {M M' n n' : ℕ} {z z' : ℤ} (h : Low L M n z)
    (hM : M' ≤ M) (hn : n ≤ n') (hz : z ≤ z') : Low L M' n' z' := by
  induction L generalizing M M' z z' with
  | nil => exact ⟨hM.trans (h.1.trans hn), h.2.trans hz⟩
  | cons g L ih =>
    obtain ⟨m, hm, h⟩ := h
    exact ⟨m, hM.trans hm, ih h le_rfl (by omega)⟩

lemma low_append {L₁ L₂ : List (ℕ → ℤ)} {M n : ℕ} {z : ℤ} :
    Low (L₁ ++ L₂) M n z ↔ ∃ m z₁, Low L₁ M m z₁ ∧ Low L₂ m n (z - z₁) := by
  induction L₁ generalizing M z with
  | nil =>
    constructor
    · intro h; exact ⟨M, 0, ⟨le_rfl, le_rfl⟩, by simpa using h⟩
    · rintro ⟨m, z₁, ⟨h1, h2⟩, h⟩; exact h.mono h1 le_rfl (by omega)
  | cons g L ih =>
    constructor
    · rintro ⟨m, hm, h⟩
      obtain ⟨m', z₁, h1, h2⟩ := ih.1 h
      exact ⟨m', z₁ + g m, ⟨m, hm, by simpa using h1⟩, by convert h2 using 1; ring⟩
    · rintro ⟨m', z₁, ⟨m, hm, h1⟩, h2⟩
      exact ⟨m, hm, ih.2 ⟨m', z₁ - g m, h1, by convert h2 using 1; ring⟩⟩

lemma Le.mono {L : List (ℕ → ℤ)} {z z' : ℤ} (h : Le L z) (hz : z ≤ z') : Le L z' :=
  fun M ↦ (h M).imp fun _ hn ↦ hn.mono le_rfl le_rfl hz

lemma le_nil {z : ℤ} : Le [] z ↔ 0 ≤ z :=
  ⟨fun h ↦ (h 0).choose_spec.2, fun h M ↦ ⟨M, le_rfl, h⟩⟩

/-- If `L₁` has value at most `z₁` and `L₁ ++ L₂` has value more than `z₁ + z₂`, then `L₂` has value
more than `z₂`. -/
lemma not_le_right {L₁ L₂ : List (ℕ → ℤ)} {z₁ z₂ : ℤ} (h₁ : Le L₁ z₁)
    (h : ¬ Le (L₁ ++ L₂) (z₁ + z₂)) : ¬ Le L₂ z₂ := by
  intro h₂
  refine h fun M ↦ ?_
  obtain ⟨m, hm⟩ := h₁ M
  obtain ⟨n, hn⟩ := h₂ m
  exact ⟨n, low_append.2 ⟨m, z₁, hm, by simpa using hn⟩⟩

/-- If `L₁` has value more than `z₁` and `L₁ ++ L₂` has value at most `z₁ + 1 + z₂`, then `L₂` has
value at most `z₂`. -/
lemma le_right {L₁ L₂ : List (ℕ → ℤ)} {z₁ z₂ : ℤ} (h₁ : ¬ Le L₁ z₁)
    (h : Le (L₁ ++ L₂) (z₁ + 1 + z₂)) : Le L₂ z₂ := by
  simp only [Le, not_forall, not_exists] at h₁
  obtain ⟨M₀, h₁⟩ := h₁
  intro M
  obtain ⟨n, hn⟩ := h (max M M₀)
  obtain ⟨m, y, h2, h3⟩ := low_append.1 hn
  have hy : z₁ < y := by
    by_contra hy
    exact h₁ m (h2.mono (le_max_right _ _) le_rfl (not_lt.1 hy))
  exact ⟨n, h3.mono ((le_max_left _ _).trans h2.le) le_rfl (by omega)⟩

/-- Comparison of two lists indexed by the same list. -/
lemma Le.map_le {ι : Type*} (T : List ι) (f f' : ι → ℕ → ℤ) (k : ι → ℤ)
    (h : ∀ P ∈ T, ∀ᶠ n in atTop, f P n ≤ f' P n + k P) {z : ℤ} (hz : Le (T.map f') z) :
    Le (T.map f) (z + (T.map k).sum) := by
  have key : ∃ M₀, ∀ M n z, M₀ ≤ M → Low (T.map f') M n z →
      Low (T.map f) M n (z + (T.map k).sum) := by
    clear hz
    induction T with
    | nil => exact ⟨0, fun M n z _ h ↦ by simpa using h⟩
    | cons P T ih =>
      obtain ⟨M₁, h1⟩ := ih fun Q hQ ↦ h Q (List.mem_cons_of_mem _ hQ)
      obtain ⟨M₂, h2⟩ := eventually_atTop.1 (h P List.mem_cons_self)
      refine ⟨max M₁ M₂, fun M n z hM hl ↦ ?_⟩
      obtain ⟨m, hm, hl⟩ := hl
      refine ⟨m, hm, (h1 m n _ (by omega) hl).mono le_rfl le_rfl ?_⟩
      have := h2 m (by omega)
      simp only [List.map_cons, List.sum_cons]
      omega
  obtain ⟨M₀, key⟩ := key
  intro M
  obtain ⟨n, hn⟩ := hz (max M M₀)
  exact ⟨n, (key _ _ _ (le_max_right _ _) hn).mono (le_max_left _ _) le_rfl le_rfl⟩

/-- The largest absolute value of `g` up to `n`. -/
def runMax (g : ℕ → ℤ) (n : ℕ) : ℕ := (Finset.range (n + 1)).sup fun m ↦ (g m).natAbs

lemma natAbs_le_runMax (g : ℕ → ℤ) {m n : ℕ} (h : m ≤ n) : (g m).natAbs ≤ runMax g n :=
  Finset.le_sup (f := fun m ↦ (g m).natAbs) (Finset.mem_range.2 (by omega))

/-- A bound for all sums along chains that end at `n` or before. -/
def bound (L : List (ℕ → ℤ)) (n : ℕ) : ℕ := (L.map fun g ↦ runMax g n).sum

lemma Low.bound_le {L : List (ℕ → ℤ)} {M n : ℕ} {z : ℤ} (h : Low L M n z) :
    -(bound L n : ℤ) ≤ z := by
  induction L generalizing M z with
  | nil => simpa [bound] using h.2
  | cons g L ih =>
    obtain ⟨m, hm, h⟩ := h
    have h1 := ih h
    have h2 := natAbs_le_runMax g h.le
    simp only [bound, List.map_cons, List.sum_cons, Nat.cast_add] at h1 ⊢
    omega

lemma low_concat {L : List (ℕ → ℤ)} {g : ℕ → ℤ} {M n : ℕ} {z : ℤ} :
    Low (L ++ [g]) M n z ↔ ∃ m ≤ n, Low L M m (z - g m) := by
  rw [low_append]
  constructor
  · rintro ⟨m, z₁, h1, m', h2, h3, h4⟩
    exact ⟨m', h3, h1.mono le_rfl h2 (by omega)⟩
  · rintro ⟨m, h1, h2⟩
    exact ⟨m, _, h2, m, le_rfl, h1, by omega⟩

/-- The start of a chain can be moved to the right without raising the sum, if the chain ends far
enough to the right, and if no initial segment of the list has value `+∞`. -/
lemma exists_restart (L : List (ℕ → ℤ)) (hL : ∀ H, H <+: L → ∃ z, Le H z) :
    ∃ M₀, ∀ j, ∃ R, ∀ p, R ≤ p → ∀ z, Low L M₀ p z → Low L j p z := by
  induction L using List.reverseRecOn with
  | nil => exact ⟨0, fun j ↦ ⟨j, fun p hp z h ↦ ⟨hp, h.2⟩⟩⟩
  | append_singleton L g ih =>
    by_cases hb : ∀ z, Le (L ++ [g]) z
    · obtain ⟨M₀, h0⟩ := ih fun H hH ↦ hL H (hH.trans (List.prefix_append _ _))
      refine ⟨M₀, fun j ↦ ?_⟩
      obtain ⟨R₀, hR⟩ := h0 j
      obtain ⟨n', hn'⟩ := hb (-(bound (L ++ [g]) R₀ : ℤ)) j
      refine ⟨max R₀ n', fun p hp z h ↦ ?_⟩
      obtain ⟨m, hm, h1⟩ := low_concat.1 h
      by_cases hmR : R₀ ≤ m
      · exact low_concat.2 ⟨m, hm, hR m hmR _ h1⟩
      · have h2 : Low (L ++ [g]) M₀ R₀ z := low_concat.2 ⟨m, by omega, h1⟩
        exact hn'.mono le_rfl (by omega) h2.bound_le
    · push Not at hb
      obtain ⟨z₀, hz₀⟩ := hb
      obtain ⟨l, hl, hmin⟩ := Int.exists_least_of_bdd (P := fun z ↦ Le (L ++ [g]) z)
        ⟨z₀, fun z hz ↦ by
          by_contra hlt; exact hz₀ (hz.mono (by omega))⟩ (hL _ List.prefix_rfl)
      have hl' : ¬ Le (L ++ [g]) (l - 1) := fun h ↦ by have := hmin _ h; omega
      simp only [Le, not_forall, not_exists] at hl'
      obtain ⟨M₁, hM₁⟩ := hl'
      refine ⟨M₁, fun j ↦ ?_⟩
      obtain ⟨n', hn'⟩ := hl j
      refine ⟨n', fun p hp z h ↦ hn'.mono le_rfl hp ?_⟩
      by_contra hlt
      exact hM₁ p (h.mono le_rfl le_rfl (by omega))

/-- A size function between two sets `I ⊆ Y`. -/
structure SizeOn {α : Type*} (g : ℕ → Set α → ℤ) (I Y : Set α) : Prop where
  mono : ∀ n A B, I ⊆ A → A ⊆ B → B ⊆ Y → g n A ≤ g n B
  one : ∀ n A y, I ⊆ A → insert y A ⊆ Y → g n (insert y A) ≤ g n A + 1
  shift : ∀ A y, I ⊆ A → insert y A ⊆ Y → y ∉ A → ∀ᶠ n in atTop, g n (insert y A) = g n A + 1
  loc : ∀ n, ∃ K : Set α, K.Finite ∧ ∀ A B, I ⊆ A → A ⊆ Y → I ⊆ B → B ⊆ Y →
    A ∩ K = B ∩ K → g n A = g n B

section Interpolation

variable {α : Type*} {g : ℕ → Set α → ℤ} {I Y : Set α} (L₁ L₃ : List (ℕ → ℤ))

/-- The value of the list with `Z` in the middle place is at most `z`. -/
def LeAt (g : ℕ → Set α → ℤ) (Z : Set α) (z : ℤ) : Prop :=
  Le (L₁ ++ (fun n ↦ g n Z) :: L₃) z

/-- A chain that starts at `M` or later and has sum at most `z`, with `Z` in the middle place. -/
def Bad (g : ℕ → Set α → ℤ) (Z : Set α) (M : ℕ) (z : ℤ) : Prop :=
  ∃ n p z₁, Low L₁ M p z₁ ∧ Low L₃ p n (z - z₁ - g p Z)

variable {L₁ L₃}

lemma leAt_iff {Z : Set α} {z : ℤ} : LeAt L₁ L₃ g Z z ↔ ∀ M, Bad L₁ L₃ g Z M z := by
  refine forall_congr' fun M ↦ exists_congr fun n ↦ ?_
  rw [low_append]
  constructor
  · rintro ⟨m, z₁, h1, p, h2, h3⟩
    exact ⟨p, z₁, h1.mono le_rfl h2 le_rfl, h3⟩
  · rintro ⟨p, z₁, h1, h3⟩
    exact ⟨p, z₁, h1, p, le_rfl, h3⟩

lemma Bad.anti {Z : Set α} {M M' : ℕ} {z : ℤ} (h : Bad L₁ L₃ g Z M z) (hM : M' ≤ M) :
    Bad L₁ L₃ g Z M' z := by
  obtain ⟨n, p, z₁, h1, h2⟩ := h
  exact ⟨n, p, z₁, h1.mono hM le_rfl le_rfl, h2⟩

lemma Bad.of_le {Z Z' : Set α} {M : ℕ} {z z' : ℤ} (h : Bad L₁ L₃ g Z M z)
    (hg : ∀ n, g n Z' + z ≤ g n Z + z') : Bad L₁ L₃ g Z' M z' := by
  obtain ⟨n, p, z₁, h1, h2⟩ := h
  exact ⟨n, p, z₁, h1, h2.mono le_rfl le_rfl (by have := hg p; omega)⟩

lemma leAt_insert (hg : SizeOn g I Y) {A : Set α} {y : α} (hA : I ⊆ A) (hy : insert y A ⊆ Y)
    (hyA : y ∉ A) {z : ℤ} : LeAt L₁ L₃ g (insert y A) (z + 1) ↔ LeAt L₁ L₃ g A z := by
  obtain ⟨M₀, h0⟩ := eventually_atTop.1 (hg.shift A y hA hy hyA)
  rw [leAt_iff, leAt_iff]
  constructor
  · intro h M
    obtain ⟨n, p, z₁, h1, h2⟩ := h (max M M₀)
    have := h0 p ((le_max_right _ _).trans h1.le)
    exact ⟨n, p, z₁, h1.mono (le_max_left _ _) le_rfl le_rfl, h2.mono le_rfl le_rfl (by omega)⟩
  · intro h M
    exact (h M).of_le fun n ↦ by have := hg.one n A y hA hy; omega

/-- **Interpolation.** If the value is at most `0` with `I` in the middle place and at least `0`
with `Y`, then it is exactly `0` for some set between them. -/
theorem interpolation (hIY : I ⊆ Y) (hg : SizeOn g I Y) (hL : ∀ H, H <+: L₁ → ∃ z, Le H z)
    (hI : LeAt L₁ L₃ g I 0) (hY : ¬ LeAt L₁ L₃ g Y (-1)) :
    ∃ B, I ⊆ B ∧ B ⊆ Y ∧ LeAt L₁ L₃ g B 0 ∧ ¬ LeAt L₁ L₃ g B (-1) := by
  classical
  by_cases hfin : ∃ z, ¬ LeAt L₁ L₃ g I z
  · -- the value of `I` is finite: add points one at a time
    obtain ⟨z, hz⟩ := hfin
    have key : ∀ k : ℕ, ∀ A, I ⊆ A → A ⊆ Y → LeAt L₁ L₃ g A 0 → ¬ LeAt L₁ L₃ g A (-1 - k) →
        ∃ B, I ⊆ B ∧ B ⊆ Y ∧ LeAt L₁ L₃ g B 0 ∧ ¬ LeAt L₁ L₃ g B (-1) := by
      intro k
      induction k with
      | zero => intro A h1 h2 h3 h4; exact ⟨A, h1, h2, h3, by simpa using h4⟩
      | succ k ih =>
        intro A h1 h2 h3 h4
        by_cases h5 : LeAt L₁ L₃ g A (-1)
        · have hne : ∃ y ∈ Y, y ∉ A := by
            by_contra hcon
            push Not at hcon
            exact hY ((Subset.antisymm h2 hcon) ▸ h5)
          obtain ⟨y, hyY, hyA⟩ := hne
          have hiY : insert y A ⊆ Y := insert_subset hyY h2
          refine ih (insert y A) (h1.trans (subset_insert _ _)) hiY ?_ ?_
          · simpa using (leAt_insert (L₁ := L₁) (L₃ := L₃) hg h1 hiY hyA).2 h5
          · intro h6
            refine h4 ((leAt_insert (L₁ := L₁) (L₃ := L₃) hg h1 hiY hyA).1 ?_)
            convert h6 using 1; push_cast; ring
        · exact ⟨A, h1, h2, h3, h5⟩
    refine key (z.natAbs) I Subset.rfl hIY hI fun h ↦ hz ?_
    exact Le.mono h (by omega)
  push Not at hfin
  by_cases hY0 : LeAt L₁ L₃ g Y 0
  · exact ⟨Y, hIY, Subset.rfl, hY0, hY⟩
  -- finitely many added points keep the value at `-∞`
  have hbot : ∀ F : Set α, F.Finite → I ∪ F ⊆ Y → ∀ z, LeAt L₁ L₃ g (I ∪ F) z := by
    intro F hF
    induction F, hF using Set.Finite.induction_on with
    | empty => intro _ z; simpa using hfin z
    | @insert y F _ _ ih =>
      intro hFY z
      rw [union_insert] at hFY ⊢
      have h1 := ih ((subset_insert _ _).trans hFY)
      by_cases hy : y ∈ I ∪ F
      · rw [insert_eq_of_mem hy]; exact h1 z
      · have := (leAt_insert (L₁ := L₁) (L₃ := L₃) hg subset_union_left hFY hy).2 (h1 (z - 1))
        simpa using this
  obtain ⟨M₀, hrep⟩ := exists_restart L₁ hL
  obtain ⟨M₁, hM₁⟩ : ∃ M, ¬ Bad L₁ L₃ g Y M 0 := by
    by_contra hcon; push Not at hcon; exact hY0 (leAt_iff.2 hcon)
  set N := max M₀ M₁ with hN
  have hNY : ¬ Bad L₁ L₃ g Y N 0 := fun h ↦ hM₁ (h.anti (le_max_right _ _))
  have hrep' : ∀ j, ∃ R, ∀ p, R ≤ p → ∀ z, Low L₁ N p z → Low L₁ j p z := fun j ↦
    (hrep j).imp fun R hR p hp z h ↦ hR p hp z (h.mono (le_max_left _ _) le_rfl le_rfl)
  -- the step of the deletion
  have step : ∀ j (X : Set α), I ⊆ X → X ⊆ Y → ¬ Bad L₁ L₃ g X N (-1) →
      ∃ X', I ⊆ X' ∧ X' ⊆ X ∧ ¬ Bad L₁ L₃ g X' N (-1) ∧ Bad L₁ L₃ g X' j 0 := by
    intro j X hIX hXY hX
    by_cases hj : Bad L₁ L₃ g X j 0
    · exact ⟨X, hIX, Subset.rfl, hX, hj⟩
    obtain ⟨R, hR⟩ := hrep' j
    -- a finite set that decides `g n` for all `n < R`
    choose K hKf hK using hg.loc
    set KR : Set α := ⋃ n ∈ Finset.range R, K n with hKR
    have hKRf : KR.Finite := (Finset.range R).finite_toSet.biUnion fun n _ ↦ hKf n
    have hsub : I ∪ (KR ∩ X) ⊆ X := union_subset hIX inter_subset_right
    obtain ⟨n, p, z₁, h1, h2⟩ :=
      leAt_iff.1 (hbot (KR ∩ X) (hKRf.subset inter_subset_left) (hsub.trans hXY) 0) j
    set Z₁ : Set α := (I ∪ (KR ∩ X)) ∪ (X \ K p) with hZ₁
    have hZX : Z₁ ⊆ X := union_subset hsub sdiff_subset
    have hIZ : I ⊆ Z₁ := subset_union_left.trans subset_union_left
    have hZbad : Bad L₁ L₃ g Z₁ j 0 := by
      refine ⟨n, p, z₁, h1, ?_⟩
      rwa [hK p Z₁ (I ∪ (KR ∩ X)) hIZ (hZX.trans hXY) subset_union_left (hsub.trans hXY)]
      ext x; simp only [hZ₁, mem_inter_iff, mem_union, Set.mem_sdiff]; tauto
    have hdiff : (X \ Z₁).Finite := (hKf p).subset fun x hx ↦ by
      by_contra hxK; exact hx.2 (Or.inr ⟨hx.1, hxK⟩)
    -- a largest set between `Z₁` and `X` that is bad
    have hex : ∃ k, ∃ U, Z₁ ⊆ U ∧ U ⊆ X ∧ Bad L₁ L₃ g U j 0 ∧ (X \ U).ncard = k :=
      ⟨_, Z₁, Subset.rfl, hZX, hZbad, rfl⟩
    obtain ⟨U, hU1, hU2, hU3, hU4⟩ := Nat.find_spec hex
    have hUne : ∃ y ∈ X, y ∉ U := by
      by_contra hcon
      push Not at hcon
      exact hj ((Subset.antisymm hU2 hcon) ▸ hU3)
    obtain ⟨y, hyX, hyU⟩ := hUne
    have hIU : I ⊆ U := hIZ.trans hU1
    have hiX : insert y U ⊆ X := insert_subset hyX hU2
    have hgood : ¬ Bad L₁ L₃ g (insert y U) j 0 := by
      intro hbad
      refine Nat.find_min hex (m := (X \ insert y U).ncard) ?_
        ⟨insert y U, hU1.trans (subset_insert _ _), hiX, hbad, rfl⟩
      rw [← hU4]
      refine Set.ncard_lt_ncard ⟨sdiff_subset_sdiff_right (subset_insert _ _), fun h ↦ ?_⟩
        (hdiff.subset (sdiff_subset_sdiff_right hU1))
      exact (h ⟨hyX, hyU⟩).2 (mem_insert _ _)
    have hU5 : ¬ Bad L₁ L₃ g U j (-1) := fun h ↦ hgood <| h.of_le fun n ↦ by
      have := hg.one n U y hIU (hiX.trans hXY); omega
    refine ⟨U, hIU, hU2, ?_, hU3⟩
    rintro ⟨n', p', z', h3, h4⟩
    by_cases hp : R ≤ p'
    · exact hU5 ⟨n', p', z', hR p' hp z' h3, h4⟩
    · refine hX ⟨n', p', z', h3, ?_⟩
      rwa [hK p' X U hIX hXY hIU (hU2.trans hXY)]
      ext x
      simp only [mem_inter_iff]
      refine ⟨fun hx ↦ ⟨hU1 (Or.inl (Or.inr ⟨?_, hx.1⟩)), hx.2⟩, fun hx ↦ ⟨hU2 hx.1, hx.2⟩⟩
      simp only [hKR, mem_iUnion]
      exact ⟨p', Finset.mem_range.2 (by omega), hx.2⟩
  -- iterate
  choose! next hn1 hn2 hn3 hn4 using step
  let X : ℕ → Set α := fun j ↦ Nat.rec Y (fun j X ↦ next j X) j
  have hX0 : X 0 = Y := rfl
  have hXs : ∀ j, X (j + 1) = next j (X j) := fun j ↦ rfl
  have hinv : ∀ j, I ⊆ X j ∧ X j ⊆ Y ∧ ¬ Bad L₁ L₃ g (X j) N (-1) := by
    intro j
    induction j with
    | zero => exact ⟨hIY, Subset.rfl, fun h ↦ hNY (h.of_le fun n ↦ by rw [hX0]; omega)⟩
    | succ j ih =>
      rw [hXs]
      exact ⟨hn1 j _ ih.1 ih.2.1 ih.2.2, (hn2 j _ ih.1 ih.2.1 ih.2.2).trans ih.2.1,
        hn3 j _ ih.1 ih.2.1 ih.2.2⟩
  have hanti : Antitone X := antitone_nat_of_succ_le fun j ↦ by
    rw [hXs]; exact hn2 j _ (hinv j).1 (hinv j).2.1 (hinv j).2.2
  have hIB : I ⊆ ⋂ j, X j := subset_iInter fun j ↦ (hinv j).1
  have hBX : ∀ j, ⋂ j, X j ⊆ X j := fun j ↦ iInter_subset _ j
  refine ⟨⋂ j, X j, hIB, hBX 0, leAt_iff.2 fun j ↦ ?_, fun h ↦ ?_⟩
  · have h1 := hn4 j _ (hinv j).1 (hinv j).2.1 (hinv j).2.2
    rw [← hXs] at h1
    exact h1.of_le fun n ↦ by
      have := hg.mono n _ _ hIB (hBX (j + 1)) (hinv (j + 1)).2.1; omega
  · obtain ⟨n, p, z₁, h1, h2⟩ := leAt_iff.1 h N
    obtain ⟨K, hKf, hK⟩ := hg.loc p
    -- on the finite set `K` the decreasing sequence is eventually constant
    have hstab : ∃ j, X j ∩ K = (⋂ j, X j) ∩ K := by
      have : ∀ x ∈ K, ∃ j, x ∈ X j → x ∈ ⋂ j, X j := by
        intro x _
        by_cases hx : x ∈ ⋂ j, X j
        · exact ⟨0, fun _ ↦ hx⟩
        · simp only [mem_iInter, not_forall] at hx
          exact hx.imp fun j hj h ↦ absurd h hj
      choose! J hJ using this
      obtain ⟨j, hj⟩ := (hKf.image J).bddAbove
      refine ⟨j, Subset.antisymm (fun x hx ↦ ⟨hJ x hx.2 ?_, hx.2⟩)
        (inter_subset_inter_left _ (hBX j))⟩
      exact hanti (hj (mem_image_of_mem _ hx.2)) hx.1
    obtain ⟨j, hj⟩ := hstab
    refine (hinv j).2.2 ⟨n, p, z₁, h1, ?_⟩
    rwa [hK (X j) _ (hinv j).1 (hinv j).2.1 hIB (hBX 0) hj]

end Interpolation

end CyclicFlats
