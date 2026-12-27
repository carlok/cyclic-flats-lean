import CyclicFlats.Between
import CyclicFlats.Statement

/-!
# The matroid

The sets that contain no circuit are the independent sets of a matroid on `Pt`, and the cyclic
flats of this matroid are exactly the sets `F t`, for `t` in `[0, 1]`.
-/

open Filter Set

namespace CyclicFlats

variable {S : Set Piece}

/-! ### Independence axioms -/

lemma circ_nonempty {C : Set Pt} (hC : C ∈ Circ S) : C.Nonempty := by
  obtain ⟨T, B, e, p, r, c, -, -, -, rfl⟩ := hC
  exact ⟨e, Or.inl rfl⟩

lemma not_ind {I : Set Pt} (h : ¬ Ind S I) : ∃ C ∈ Circ S, C ⊆ I := by
  unfold Ind at h; push Not at h; exact h

lemma Base.ind (hS : Final S) {T : List Piece} {B : Set Pt} (h : Base S T B) : Ind S B := by
  intro C hC hCB
  obtain ⟨b, hb⟩ := circ_nonempty hC
  obtain ⟨p, r, d, hbot⟩ := h.exists_bot b
  refine circ_inter_cocirc hS.s0 hC ⟨T, B, b, p, r, d, h, hCB hb, hbot, rfl⟩ b ?_
  ext y
  constructor
  · rintro ⟨hy, hy' | hy'⟩
    exacts [hy', absurd (hCB hy) hy'.1]
  · intro hy
    rw [mem_singleton_iff.1 hy]
    exact ⟨hb, Or.inl rfl⟩

lemma IsTop.le_of_tight {T : List Piece} {B : Set Pt} {e : Pt} {p r : List Piece} {c : L}
    (h : IsTop T B e p r c) {p' r' : List Piece} {s : L} (hT : T = p' ++ r') (hp : Path p' ⊥ s)
    (hs : ¬ V p' B (-1)) (he : e ∈ F s) : c ≤ s :=
  not_lt.1 fun hlt ↦ hs (h.first p' r' s hT hp he hlt)

lemma exists_maximal (hS : Final S) {I X : Set Pt} (hI : Ind S I) (hIX : I ⊆ X) :
    ∃ T B, Base S T B ∧ I ⊆ B ∧ Maximal (fun K ↦ Ind S K ∧ K ⊆ X) (B ∩ X) := by
  obtain ⟨T, B, p, r, s, hB, hT, hp, htight, hIB, hlow, hhigh⟩ := exists_base_between hS hI hIX
  refine ⟨T, B, hB, hIB, ⟨(hB.ind hS).mono inter_subset_left, inter_subset_right⟩, ?_⟩
  rintro K ⟨hK, hKX⟩ hle x hx
  refine ⟨?_, hKX hx⟩
  by_contra hxB
  have hxs : x ∈ F s := by
    by_contra h
    exact hxB (hhigh x (hKX hx) h)
  obtain ⟨p', r', c, htop⟩ := hB.exists_top x
  have hcs := htop.le_of_tight hT hp htight hxs
  refine hK _ ⟨T, B, x, p', r', c, hB, hxB, htop, rfl⟩ ?_
  rintro y (rfl | hy)
  · exact hx
  · exact hle ⟨hy.1, hlow y hy.1 (F_mono hcs hy.2)⟩

lemma ind_aug (hS : Final S) {I B : Set Pt} (hI : Ind S I) (hnot : ¬ Maximal (Ind S) I)
    (hB : Maximal (Ind S) B) : ∃ x ∈ B \ I, Ind S (insert x I) := by
  by_contra hcon
  push Not at hcon
  refine hnot ⟨hI, fun K hK hIK e heK ↦ ?_⟩
  by_contra heI
  have hie : Ind S (insert e I) := hK.mono (insert_subset heK hIK)
  have heB : e ∉ B := fun h ↦ hcon e ⟨h, heI⟩ hie
  obtain ⟨T, B', hB', hsub, -⟩ := exists_maximal hS hie (subset_univ _)
  obtain ⟨p, r, d, hbot⟩ := hB'.exists_bot e
  have hD : insert e (B'ᶜ \ F d) ∈ Cocirc S :=
    ⟨T, B', e, p, r, d, hB', hsub (Or.inl rfl), hbot, rfl⟩
  obtain ⟨C, hC, hCB⟩ := not_ind fun h : Ind S (insert e B) ↦
    heB (hB.2 h (subset_insert _ _) (Or.inl rfl))
  have heC : e ∈ C := by
    by_contra h
    exact hB.1 C hC fun y hy ↦ (hCB hy).resolve_left fun he ↦ h (he ▸ hy)
  have hy : ∃ y ∈ C ∩ insert e (B'ᶜ \ F d), y ≠ e := by
    by_contra h
    push Not at h
    refine circ_inter_cocirc hS.s0 hC hD e (Subset.antisymm h ?_)
    intro y hy
    rw [mem_singleton_iff.1 hy]
    exact ⟨heC, Or.inl rfl⟩
  obtain ⟨y, ⟨hyC, hyD⟩, hye⟩ := hy
  have hyB : y ∈ B := (hCB hyC).resolve_left hye
  have hyB' : y ∉ B' := (hyD.resolve_left hye).1
  have hyI : y ∉ I := fun h ↦ hyB' (hsub (Or.inr h))
  obtain ⟨C₂, hC₂, hC₂I⟩ := not_ind (hcon y ⟨hyB, hyI⟩)
  have hyC₂ : y ∈ C₂ := by
    by_contra h
    exact hI C₂ hC₂ fun z hz ↦ (hC₂I hz).resolve_left fun he ↦ h (he ▸ hz)
  refine circ_inter_cocirc hS.s0 hC₂ hD y (Subset.antisymm ?_ ?_)
  · rintro z ⟨hz, hzD⟩
    rcases hC₂I hz with h | h
    · exact h
    · rcases hzD with h' | h'
      · exact absurd (h' ▸ h) heI
      · exact absurd (hsub (Or.inr h)) h'.1
  · intro z hz
    rw [mem_singleton_iff.1 hz]
    exact ⟨hyC₂, hyD⟩

/-- The matroid. -/
def mat (hS : Final S) : Matroid Pt :=
  (IndepMatroid.mk univ (Ind S)
    (fun C hC h ↦ (circ_nonempty hC).ne_empty (subset_empty_iff.1 h))
    (fun _ _ hJ h ↦ hJ.mono h)
    (fun _ _ hI hnot hB ↦ ind_aug hS hI hnot hB)
    (fun X _ I hI hIX ↦ by
      obtain ⟨T, B, -, hIB, hmax⟩ := exists_maximal hS hI hIX
      exact ⟨B ∩ X, subset_inter hIB hIX, hmax⟩)
    (fun _ _ ↦ subset_univ _)).matroid

lemma mat_indep (hS : Final S) (I : Set Pt) : (mat hS).Indep I ↔ Ind S I := Iff.rfl

lemma mat_ground (hS : Final S) : (mat hS).E = univ := rfl

lemma mat_dep (hS : Final S) (I : Set Pt) : (mat hS).Dep I ↔ ¬ Ind S I :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, subset_univ _⟩⟩

/-! ### Circuits -/

lemma isCircuit_of_mem (hS : Final S) {C : Set Pt} (hC : C ∈ Circ S) : (mat hS).IsCircuit C := by
  rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
  refine ⟨(mat_dep hS C).2 fun h ↦ h C hC Subset.rfl, ?_⟩
  obtain ⟨T, B, e, p, r, c, hB, heB, htop, rfl⟩ := hC
  intro y hy
  rw [mat_indep]
  by_cases hye : y = e
  · refine (hB.ind hS).mono ?_
    rintro z ⟨hz | hz, hzy⟩
    exacts [absurd (hz.trans hye.symm) hzy, hz.1]
  · have hyB := hy.resolve_left hye
    refine ((hB.exchange heB hyB.1 htop hyB.2).ind hS).mono ?_
    rintro z ⟨hz | hz, hzy⟩
    exacts [Or.inl hz, Or.inr ⟨hz.1, hzy⟩]

lemma isCircuit_iff_mem (hS : Final S) {C : Set Pt} : (mat hS).IsCircuit C ↔ C ∈ Circ S := by
  refine ⟨fun h ↦ ?_, isCircuit_of_mem hS⟩
  obtain ⟨C', hC', hsub⟩ := not_ind ((mat_dep hS C).1 h.dep)
  have := (Matroid.isCircuit_iff.1 h).2 (isCircuit_of_mem hS hC').dep hsub
  exact this ▸ hC'

/-! ### The cyclic flats -/

/-- A circuit reaches up to its top: it is not almost contained in a lower set. -/
lemma top_le (hS : Final S) {T : List Piece} {B : Set Pt} {e : Pt} {p r : List Piece} {c t : L}
    (hB : Base S T B) (htop : IsTop T B e p r c) {x : Pt}
    (h : insert e (B ∩ F c) ⊆ insert x (F t)) : c ≤ t := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨p₀, Q, rfl, rfl, -⟩ := htop.path.last (bot_le.trans_lt hlt)
  have hQT : Q ∈ T := by rw [htop.eq]; simp
  refine (hS.good Q (hB.inS Q hQT)).right (max t Q.a) (le_max_right _ _) (max_lt hlt Q.lt)
    (((hB.fit Q hQT).small2.union (small_singleton x)).mono ?_)
  rintro y ⟨hyG, hyi⟩
  by_cases hyB : y ∈ cut Q B
  · right
    refine (h (Or.inr ⟨hyB.1, hyi.1⟩)).resolve_right fun hyt ↦ ?_
    exact hyi.2 (F_mono (le_max_left _ _) hyt)
  · exact Or.inl ⟨hyG, hyB⟩

lemma isFlat_F (hS : Final S) (t : L) : (mat hS).IsFlat (F t) := by
  rw [Matroid.isFlat_iff_closure_eq]
  refine Subset.antisymm (fun e he ↦ ?_) ((mat hS).subset_closure _ (subset_univ _))
  by_contra het
  obtain ⟨C, hCs, hC, heC⟩ := (Matroid.mem_closure_iff_exists_isCircuit het).1 he
  obtain ⟨T, B, e', p, r, c, hB, -, htop, rfl⟩ := (isCircuit_iff_mem hS).1 hC
  have hct := top_le hS hB htop hCs
  refine het (F_mono hct ?_)
  rcases heC with h | h
  exacts [h ▸ htop.mem, h.2]

/-- The union of the pieces of a tiling is a base with all levels tight. -/
lemma base_car {T : List Piece} (hin : In S T) (hT : Path T ⊥ ⊤) :
    Base S T (car T) ∧ ∀ p r, T = p ++ r → ¬ V p (car T) (-1) := by
  have hcut : ∀ Q ∈ T, cut Q (car T) = Q.G := by
    intro Q hQ
    obtain ⟨r₁, r₂, hrr, c1, c2⟩ := hT.split_mem hQ
    ext x
    exact ⟨fun h ↦ mem_piece c1 c2 h.2 (hrr ▸ h.1), fun h ↦ ⟨sub_car hQ h, Q.sub h⟩⟩
  have hV : ∀ p r, T = p ++ r → ∀ z, V p (car T) z ↔ 0 ≤ z := by
    intro p r hpr z
    have h0 : ∀ g ∈ val p (car T), ∀ n, g n = 0 := by
      intro g hg n
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hg
      simp only [hcut Q (by rw [hpr]; simp [hQ]), size_self]
    have := le_append_zero (L₁ := []) h0 (z := z)
    rw [List.nil_append] at this
    exact this.trans le_nil
  refine ⟨⟨hin, hT, fun Q hQ ↦ ?_, fun p r hpr ↦ (hV p r hpr 0).2 le_rfl, fun h ↦ ?_⟩,
    fun p r hpr h ↦ ?_⟩
  · have h1 : ∀ x ∈ int Q.a Q.b, x ∈ car T ↔ x ∈ Q.G := fun x hx ↦ by
      rw [← mem_cut hx, hcut Q hQ]
    exact ⟨small_empty.mono fun x hx ↦ hx.1.2 ((h1 x hx.2).1 hx.1.1),
      small_empty.mono fun x hx ↦ hx.1.2 ((h1 x hx.2).2 hx.1.1)⟩
  · have := (hV T [] (by simp) (-1)).1 h; omega
  · have := (hV p r hpr (-1)).1 h; omega

lemma isCyclicFlat_F (hS : Final S) (t : L) : IsCyclicFlat (mat hS) (F t) := by
  refine ⟨isFlat_F hS t, fun e he ↦ ?_⟩
  obtain ⟨c, p, q, h1, h2, hp, hq, hpp, hqp⟩ := hS.dns (ps e) t (mem_F.1 he)
  have hT : Path (p ++ q) ⊥ ⊤ := path_append.2 ⟨c, hpp, hqp⟩
  obtain ⟨hB, htight⟩ := base_car (in_append.2 ⟨hp, hq⟩) hT
  have hec : e ∈ F c := mem_F.2 h1
  by_cases heB : e ∈ car (p ++ q)
  · -- a point outside the base, on the piece `P` that contains the level of `e`
    obtain ⟨p₁, P, p₂, hpP, a1, a2, a3, a4⟩ := hpp.exists_piece bot_le h1
    have hTP : p ++ q = p₁ ++ P :: (p₂ ++ q) := by rw [hpP]; simp
    have hne : ∃ y ∈ int P.a P.b, y ∉ P.G := by
      by_contra hcon
      push Not at hcon
      exact (hS.good P (hp P (by rw [hpP]; simp))).left P.b P.lt le_rfl
        (small_empty.mono fun y hy ↦ hy.2 (hcon y hy.1))
    obtain ⟨y, hy, hyG⟩ := hne
    have hyB : y ∉ car (p ++ q) := fun h ↦ hyG (by
      obtain ⟨m, k1, k2, k3⟩ := path_append.1 (hTP ▸ hT)
      exact mem_piece (k2 ▸ k1) k3 hy (hTP ▸ h))
    have hyc : y ∈ F c := F_mono a2.le hy.1
    obtain ⟨p', r', c', htop⟩ := hB.exists_top y
    have hc' : c' ≤ c := htop.le_of_tight rfl hpp (htight p q rfl) hyc
    have hPc' : P.b ≤ c' := by
      rcases prefix_cases hTP htop.eq with ⟨s, rfl⟩ | ⟨s, rfl, -⟩
      · obtain ⟨m, k1, k2⟩ := path_append.1 a1
        obtain rfl := k1.end_eq htop.path
        exact absurd (F_mono k2.le htop.mem) hy.2
      · obtain ⟨m, -, -, k2⟩ := path_append.1 htop.path
        exact k2.le
    refine ⟨_, isCircuit_of_mem hS ⟨_, _, y, p', r', c', hB, hyB, htop, rfl⟩, ?_, Or.inr ⟨heB, ?_⟩⟩
    · rintro z (rfl | hz)
      exacts [F_mono h2.le hyc, F_mono (hc'.trans h2.le) hz.2]
    · exact mem_F.2 (a4.trans_le hPc')
  · obtain ⟨p', r', c', htop⟩ := hB.exists_top e
    have hc' : c' ≤ c := htop.le_of_tight rfl hpp (htight p q rfl) hec
    refine ⟨_, isCircuit_of_mem hS ⟨_, _, e, p', r', c', hB, heB, htop, rfl⟩, ?_, Or.inl rfl⟩
    rintro z (rfl | hz)
    exacts [he, F_mono (hc'.trans h2.le) hz.2]

lemma eq_F_of_isCyclicFlat (hS : Final S) {G : Set Pt} (hG : IsCyclicFlat (mat hS) G) :
    ∃ t, G = F t := by
  set A : Set L := {c | ∃ T B e p r, Base S T B ∧ e ∉ B ∧ IsTop T B e p r c ∧
    insert e (B ∩ F c) ⊆ G} with hA
  refine ⟨sSup A, Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_⟩
  · obtain ⟨C, hC, hCG, hxC⟩ := hG.cyclic x hx
    obtain ⟨T, B, e, p, r, c, hB, heB, htop, rfl⟩ := (isCircuit_iff_mem hS).1 hC
    have hc : c ≤ sSup A := le_sSup ⟨T, B, e, p, r, hB, heB, htop, hCG⟩
    refine F_mono hc ?_
    rcases hxC with h | h
    exacts [h ▸ htop.mem, h.2]
  · obtain ⟨c, ⟨T, B, e, p, r, hB, heB, htop, hCG⟩, hxc⟩ := lt_sSup_iff.1 (mem_F.1 hx)
    have hxc' : x ∈ F c := mem_F.2 hxc
    by_cases hxB : x ∈ B
    · exact hCG (Or.inr ⟨hxB, hxc'⟩)
    by_contra hxG
    obtain ⟨p', r', c', htop'⟩ := hB.exists_top x
    have hc' : c' ≤ c := htop'.le_of_tight htop.eq htop.path htop.tight hxc'
    refine hxG ?_
    rw [← (Matroid.isFlat_iff_closure_eq.1 hG.isFlat)]
    refine (Matroid.mem_closure_iff_exists_isCircuit hxG).2 ⟨insert x (B ∩ F c'), ?_,
      isCircuit_of_mem hS ⟨T, B, x, p', r', c', hB, hxB, htop', rfl⟩, Or.inl rfl⟩
    exact insert_subset_insert fun y hy ↦ hCG (Or.inr ⟨hy.1, F_mono hc' hy.2⟩)

/-- The cyclic flats form the interval `[0, 1]`. -/
theorem realises_mat (hS : Final S) : Realises (mat hS) L := by
  have hmono : StrictMono fun t : L ↦
      (⟨F t, isCyclicFlat_F hS t⟩ : {G : Set Pt // IsCyclicFlat (mat hS) G}) := by
    intro u v huv
    refine lt_of_le_not_ge (show F u ⊆ F v from F_mono huv.le) fun h ↦ ?_
    have h' : F v ⊆ F u := h
    refine not_small_int huv (small_empty.mono fun x hx ↦ hx.2 (h' hx.1))
  refine ⟨(hmono.orderIsoOfSurjective _ fun G ↦ ?_).symm⟩
  obtain ⟨t, ht⟩ := eq_F_of_isCyclicFlat hS G.2
  exact ⟨t, Subtype.ext ht.symm⟩

/-- **Theorem.** Some matroid has the interval `[0, 1]` as its lattice of cyclic flats. -/
theorem intervalRealised : IntervalRealised := by
  obtain ⟨S, hS⟩ := exists_final
  exact ⟨Pt, mat hS, realises_mat hS⟩

end CyclicFlats
