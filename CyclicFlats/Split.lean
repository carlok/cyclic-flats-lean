import CyclicFlats.Blocks

/-!
# Positions, intervals and simultaneous splitting

The splitting lemma follows OpenAI's Lean proof (`simultaneous_reservations` and the independent
columns in `openai/math`): fewer than continuum many sets that are not small can be split at once.
-/

open Filter Set

namespace CyclicFlats

/-- The levels. -/
abbrev L : Type := Icc (0 : ℝ) 1

/-- The position of a point. -/
noncomputable def pos (x : Pt) : ℝ := (x.2.1 : ℕ) / 2 ^ x.1

/-- The points with position less than `t`. -/
def F (t : L) : Set Pt := {x | pos x < t}

/-- The points with position in `[u, v)`. -/
def int (u v : L) : Set Pt := F v \ F u

lemma pos_nonneg (x : Pt) : 0 ≤ pos x := by unfold pos; positivity

lemma pos_lt_one (x : Pt) : pos x < 1 := by
  unfold pos
  rw [div_lt_one (by positivity)]
  exact_mod_cast x.2.1.2

lemma F_mono {u v : L} (h : u ≤ v) : F u ⊆ F v := fun x hx ↦ by
  have h1 : pos x < u := hx
  exact h1.trans_le (Subtype.coe_le_coe.2 h)

lemma F_bot : F ⊥ = ∅ := by
  ext x; simpa [F] using pos_nonneg x

lemma F_top : F ⊤ = univ := by
  ext x; simpa [F] using pos_lt_one x

lemma mem_int {u v : L} {x : Pt} : x ∈ int u v ↔ (u : ℝ) ≤ pos x ∧ pos x < v := by
  simp [int, F, and_comm]

lemma int_mono {u v u' v' : L} (h : u' ≤ u) (h' : v ≤ v') : int u v ⊆ int u' v' := fun x hx ↦ by
  rw [mem_int] at hx ⊢
  exact ⟨le_trans (Subtype.coe_le_coe.2 h) hx.1, hx.2.trans_le (Subtype.coe_le_coe.2 h')⟩

/-- The position as a level. -/
noncomputable def ps (x : Pt) : L := ⟨pos x, pos_nonneg x, (pos_lt_one x).le⟩

lemma mem_int' {u v : L} {x : Pt} : x ∈ int u v ↔ u ≤ ps x ∧ ps x < v := mem_int

lemma mem_F {t : L} {x : Pt} : x ∈ F t ↔ ps x < t := Iff.rfl

/-- The column of an infinite binary sequence. -/
def col (t : ℕ → Bool) : Set Pt := {x | x.2.2 (fun i ↦ t i) = true}

lemma card_pattern {m : ℕ} (A : Finset (Fin m → Bool)) (v : (Fin m → Bool) → Bool) :
    {f : (Fin m → Bool) → Bool | ∀ s ∈ A, f s = v s}.ncard * 2 ^ A.card = 2 ^ 2 ^ m := by
  classical
  have h1 : {f : (Fin m → Bool) → Bool | ∀ s ∈ A, f s = v s} =
      (Fintype.piFinset fun s ↦ if s ∈ A then {v s} else (Finset.univ : Finset Bool) :
        Finset ((Fin m → Bool) → Bool)) := by
    ext f
    simp only [mem_ofPred_eq, Finset.mem_coe, Fintype.mem_piFinset]
    refine forall_congr' fun s ↦ ?_
    split_ifs with h <;> simp [h]
  rw [h1, ncard_coe_finset, Fintype.card_piFinset]
  have h2 : ∀ s : Fin m → Bool, (if s ∈ A then {v s} else (Finset.univ : Finset Bool)).card =
      if s ∈ A then 1 else 2 := fun s ↦ by split_ifs <;> simp
  have h3 : (2 : ℕ) ^ A.card = ∏ s : Fin m → Bool, if s ∈ A then 2 else 1 := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    congr 1
    ext s; simp
  simp_rw [h2]
  rw [h3, ← Finset.prod_mul_distrib]
  have h4 : ∀ s : Fin m → Bool, ((if s ∈ A then 1 else 2) * if s ∈ A then 2 else 1) = 2 :=
    fun s ↦ by split_ifs <;> rfl
  simp_rw [h4]
  simp

/-- The points that lie in the columns `t ∈ Q` as prescribed by `w`. -/
def pat (Q : Finset (ℕ → Bool)) (w : (ℕ → Bool) → Bool) : Set Pt :=
  {x | ∀ t ∈ Q, (x ∈ col t ↔ w t = true)}

lemma eventually_injOn (Q : Finset (ℕ → Bool)) :
    ∀ᶠ m : ℕ in atTop, Set.InjOn (fun (t : ℕ → Bool) (i : Fin m) ↦ t i) Q := by
  have : ∀ t ∈ Q, ∀ s ∈ Q, ∀ᶠ m : ℕ in atTop,
      (fun i : Fin m ↦ t i) = (fun i : Fin m ↦ s i) → t = s := by
    intro t _ s _
    by_cases h : t = s
    · exact Eventually.of_forall fun _ _ ↦ h
    · obtain ⟨k, hk⟩ := Function.ne_iff.1 h
      filter_upwards [eventually_gt_atTop k] with m hm he
      exact absurd (congrFun he ⟨k, hm⟩) hk
  have h2 : ∀ᶠ m : ℕ in atTop, ∀ t ∈ Q, ∀ s ∈ Q,
      (fun i : Fin m ↦ t i) = (fun i : Fin m ↦ s i) → t = s := by
    rw [Filter.eventually_all_finset]
    intro t ht
    rw [Filter.eventually_all_finset]
    exact fun s hs ↦ this t ht s hs
  filter_upwards [h2] with m hm t ht s hs he using hm t ht s hs he

/-- The number of points of a pattern over a set `J` of first coordinates. -/
lemma cnt_pat (Q : Finset (ℕ → Bool)) (w : (ℕ → Bool) → Bool) :
    ∀ᶠ m in atTop, ∀ J : Set (Fin (2 ^ m)),
      {x : Blk m | x.1 ∈ J ∧ (⟨m, x⟩ : Pt) ∈ pat Q w}.ncard * 2 ^ Q.card = J.ncard * 2 ^ 2 ^ m := by
  classical
  filter_upwards [eventually_injOn Q] with m hm J
  set res : (ℕ → Bool) → (Fin m → Bool) := fun t i ↦ t i with hres
  -- the prescribed values as a function of the finite strings
  have hv : ∃ v : (Fin m → Bool) → Bool, ∀ t ∈ Q, v (res t) = w t := by
    refine ⟨fun s ↦ if h : ∃ t ∈ Q, res t = s then w h.choose else false, fun t ht ↦ ?_⟩
    have h : ∃ t' ∈ Q, res t' = res t := ⟨t, ht, rfl⟩
    beta_reduce
    rw [dite_eq_left h]
    congr 1
    exact hm h.choose_spec.1 ht h.choose_spec.2
  obtain ⟨v, hv⟩ := hv
  have h1 : {x : Blk m | x.1 ∈ J ∧ (⟨m, x⟩ : Pt) ∈ pat Q w} =
      J ×ˢ {f : (Fin m → Bool) → Bool | ∀ s ∈ Q.image res, f s = v s} := by
    ext ⟨i, f⟩
    simp only [mem_ofPred_eq, mem_prod, Finset.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, pat, col]
    refine and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
    rw [hv t ht]
    change (f (res t) = true ↔ w t = true) ↔ f (res t) = w t
    cases f (res t) <;> cases w t <;> simp
  rw [h1, ncard_prod, mul_assoc, ← Finset.card_image_of_injOn hm, card_pattern]

/-- Patterns are not small on any interval. -/
lemma not_small_pat {u v : L} (huv : u < v) (Q : Finset (ℕ → Bool)) (w : (ℕ → Bool) → Bool) :
    ¬ Small (int u v ∩ pat Q w) := by
  -- a dyadic interval inside `[u, v)`
  have huv' : (0 : ℝ) < v - u := sub_pos.2 huv
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt (2 / ((v : ℝ) - u)) (one_lt_two)
  rw [div_lt_iff₀ huv'] at hm₀
  set i₀ := ⌈(u : ℝ) * 2 ^ m₀⌉₊ with hi₀
  have hu0 : (0 : ℝ) ≤ u := u.2.1
  have h1 : (u : ℝ) * 2 ^ m₀ ≤ i₀ := Nat.le_ceil _
  have h2 : (i₀ : ℝ) + 1 ≤ v * 2 ^ m₀ := by
    have := (Nat.ceil_lt_add_one (a := (u : ℝ) * 2 ^ m₀) (by positivity)).le
    rw [← hi₀] at this
    nlinarith
  intro hsmall
  obtain ⟨m, hm, hm1, hm2⟩ := ((eventually_ge_atTop m₀).and ((cnt_pat Q w).and
    (hsmall (2 ^ m₀ * 2 ^ Q.card + 1)))).exists
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  set J : Set (Fin (2 ^ (m₀ + d))) := {i | i₀ * 2 ^ d ≤ (i : ℕ) ∧ (i : ℕ) < (i₀ + 1) * 2 ^ d}
    with hJ
  have hle : (i₀ + 1) * 2 ^ d ≤ 2 ^ (m₀ + d) := by
    rw [pow_add]
    refine Nat.mul_le_mul_right _ ?_
    have : ((i₀ + 1 : ℕ) : ℝ) ≤ ((2 ^ m₀ : ℕ) : ℝ) := by
      push_cast
      refine h2.trans ?_
      have := v.2.2
      have h3 : (0 : ℝ) < 2 ^ m₀ := by positivity
      nlinarith
    exact_mod_cast this
  have hJcard : J.ncard = 2 ^ d := by
    have h3 : (fun i : Fin (2 ^ (m₀ + d)) ↦ (i : ℕ)) '' J =
        (Finset.Ico (i₀ * 2 ^ d) ((i₀ + 1) * 2 ^ d) : Finset ℕ) := by
      ext i
      simp only [mem_image, hJ, mem_ofPred_eq, Finset.coe_Ico, mem_Ico]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hi; exact ⟨⟨i, hi.2.trans_le hle⟩, hi, rfl⟩
    rw [← ncard_image_of_injective J Fin.val_injective, h3, ncard_coe_finset, Nat.card_Ico]
    rw [add_mul, one_mul, Nat.add_sub_cancel_left]
  have hsub : {x : Blk (m₀ + d) | x.1 ∈ J ∧ (⟨m₀ + d, x⟩ : Pt) ∈ pat Q w}.ncard ≤
      cnt (int u v ∩ pat Q w) (m₀ + d) := by
    refine ncard_le_ncard (fun x hx ↦ ⟨?_, hx.2⟩) (toFinite _)
    obtain ⟨⟨ha, hb⟩, -⟩ := hx
    rw [mem_int]
    unfold pos
    have h3 : (0 : ℝ) < 2 ^ m₀ := by positivity
    have h4 : (0 : ℝ) < 2 ^ d := by positivity
    have ha' : (i₀ : ℝ) * 2 ^ d ≤ (x.1 : ℕ) := by exact_mod_cast ha
    have hb' : ((x.1 : ℕ) : ℝ) < (i₀ + 1) * 2 ^ d := by exact_mod_cast hb
    simp only
    rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity), pow_add]
    constructor <;> nlinarith
  have h5 := hm1 J
  rw [hJcard] at h5
  have h6 : N (m₀ + d) = 2 ^ m₀ * (2 ^ d * 2 ^ 2 ^ (m₀ + d)) := by unfold N; rw [pow_add]; ring
  rw [← h5] at h6
  set a := {x : Blk (m₀ + d) | x.1 ∈ J ∧ (⟨m₀ + d, x⟩ : Pt) ∈ pat Q w}.ncard with ha
  have h7 : N (m₀ + d) ≤ (2 ^ m₀ * 2 ^ Q.card) * cnt (int u v ∩ pat Q w) (m₀ + d) := by
    rw [h6]
    calc 2 ^ m₀ * (a * 2 ^ Q.card) = (2 ^ m₀ * 2 ^ Q.card) * a := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hsub
  have h8 := N_pos (m₀ + d)
  have h9 : cnt (int u v ∩ pat Q w) (m₀ + d) = 0 := by
    rw [add_mul, one_mul] at hm2; omega
  rw [h9, mul_zero] at h7
  omega

lemma not_small_int {u v : L} (huv : u < v) : ¬ Small (int u v) := fun h ↦
  not_small_pat huv ∅ (fun _ ↦ true) (h.mono inter_subset_left)

/-- A set that is not small is split by all but finitely many columns. -/
lemma finite_bad {S : Set Pt} (hS : ¬ Small S) :
    {t : ℕ → Bool | Small (S ∩ col t) ∨ Small (S \ col t)}.Finite := by
  classical
  by_contra hinf
  obtain ⟨k, hk⟩ := not_small hS
  obtain ⟨Q, hQ, hQc⟩ := Set.Infinite.exists_subset_card_eq hinf (2 * k)
  set w : (ℕ → Bool) → Bool := fun t ↦ if Small (S ∩ col t) then false else true with hw
  set R : (ℕ → Bool) → Set Pt := fun t ↦ if Small (S ∩ col t) then S ∩ col t else S \ col t with hR
  have hRs : Small (⋃ t ∈ Q, R t) := small_biUnion Q R fun t ht ↦ by
    simp only [hR]
    split_ifs with h
    · exact h
    · exact (hQ ht).resolve_left h
  have hcov : S ⊆ (⋃ t ∈ Q, R t) ∪ pat Q w := by
    intro x hx
    by_cases h : x ∈ pat Q w
    · exact Or.inr h
    · left
      simp only [pat, mem_ofPred_eq, not_forall] at h
      obtain ⟨t, ht, h⟩ := h
      simp only [mem_iUnion]
      refine ⟨t, ht, ?_⟩
      simp only [hR, hw] at h ⊢
      split_ifs at h ⊢ with h1
      · exact ⟨hx, by simpa using h⟩
      · exact ⟨hx, by simpa using h⟩
  obtain ⟨m, hm, hm1, hm2⟩ := (hk.and_eventually ((cnt_pat Q w).and (hRs (2 * k)))).exists
  have h1 := hm1 univ
  rw [hQc, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  have h2 : cnt (pat Q w) m * 2 ^ (2 * k) = N m := by
    rw [N, ← h1]; congr 1; unfold cnt; congr 1; ext x; simp
  have h3 : 2 * k ≤ 2 ^ (2 * k) := Nat.lt_two_pow_self.le
  have h4 : 2 * k * cnt (pat Q w) m ≤ N m := by
    rw [← h2, mul_comm]; exact Nat.mul_le_mul_left _ h3
  have h5 := (cnt_mono hcov m).trans (cnt_union_le _ _ m)
  nlinarith

/-- **Splitting.** Fewer than continuum many sets that are not small can be split at once. -/
theorem exists_split {ι : Type} (hι : Cardinal.mk ι < Cardinal.continuum) (S : ι → Set Pt) :
    ∃ H : Set Pt, ∀ i, ¬ Small (S i) → ¬ Small (S i ∩ H) ∧ ¬ Small (S i \ H) := by
  classical
  let B : ι → Set (ℕ → Bool) := fun i ↦
    if Small (S i) then ∅ else {t | Small (S i ∩ col t) ∨ Small (S i \ col t)}
  have hB : ∀ i, (B i).Finite := fun i ↦ by
    simp only [B]; split_ifs with h
    exacts [finite_empty, finite_bad h]
  have hcard : Cardinal.mk (⋃ i, B i) < Cardinal.continuum := by
    calc Cardinal.mk (⋃ i, B i) ≤ Cardinal.mk ι * ⨆ i, Cardinal.mk (B i) := Cardinal.mk_iUnion_le B
      _ ≤ max (Cardinal.mk ι) Cardinal.aleph0 * max (Cardinal.mk ι) Cardinal.aleph0 := by
        refine mul_le_mul' (le_max_left _ _) (ciSup_le' fun i ↦ ?_)
        have := (hB i).to_subtype
        exact (Cardinal.mk_lt_aleph0 (α := B i)).le.trans (le_max_right _ _)
      _ = max (Cardinal.mk ι) Cardinal.aleph0 := Cardinal.mul_eq_self (le_max_right _ _)
      _ < _ := max_lt hι Cardinal.aleph0_lt_continuum
  have hne : (⋃ i, B i) ≠ univ := fun h ↦ by
    rw [h, Cardinal.mk_univ] at hcard
    have : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by simp
    rw [this] at hcard
    exact lt_irrefl _ hcard
  obtain ⟨t, ht⟩ := (Set.ne_univ_iff_exists_notMem _).1 hne
  refine ⟨col t, fun i hi ↦ ?_⟩
  have h1 : t ∉ B i := fun h ↦ ht (mem_iUnion.2 ⟨i, h⟩)
  simp only [B, ite_eq_right hi, mem_ofPred_eq, not_or] at h1
  exact h1

end CyclicFlats
