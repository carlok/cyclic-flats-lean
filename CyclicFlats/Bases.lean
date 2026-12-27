import CyclicFlats.Size
import CyclicFlats.Extend

/-!
# Bases over tilings, circuits, cocircuits

A base over a tiling `T` differs from `T` by small sets, has value at most `0` at every level and
value `0` at the top. Levels with value `0` are tight. The circuit of `e ∉ B` consists of `e` and
the points of `B` below the first tight level above `e`; the cocircuit of `b ∈ B` consists of `b`
and the points outside `B` above the last tight level below `b`. The main result is
`circ_inter_cocirc`: a circuit and a cocircuit never meet in exactly one point.
-/

open Filter Set

namespace CyclicFlats

lemma notMem_F {t : L} {x : Pt} : x ∉ F t ↔ t ≤ ps x := by rw [mem_F, not_lt]

/-- The part of `B` on the interval of `P`. -/
def cut (P : Piece) (B : Set Pt) : Set Pt := B ∩ int P.a P.b

/-- The size functions of `B` against the pieces of `p`. -/
noncomputable def val (p : List Piece) (B : Set Pt) : List (ℕ → ℤ) :=
  p.map fun P n ↦ size P.G n (cut P B)

/-- The value of `B` along `p` is at most `z`. -/
def V (p : List Piece) (B : Set Pt) (z : ℤ) : Prop := Le (val p B) z

/-- `B` and `P` differ by small sets on the interval of `P`. -/
def FitP (P : Piece) (B : Set Pt) : Prop := LeS B P.G P.a P.b ∧ LeS P.G B P.a P.b

lemma FitP.small1 {P : Piece} {B : Set Pt} (h : FitP P B) : Small (cut P B \ P.G) :=
  Small.mono h.1 fun _ hx ↦ ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩

lemma FitP.small2 {P : Piece} {B : Set Pt} (h : FitP P B) : Small (P.G \ cut P B) :=
  Small.mono h.2 fun _ hx ↦ ⟨⟨hx.1, fun h' ↦ hx.2 ⟨h', P.sub hx.1⟩⟩, P.sub hx.1⟩

lemma FitP.congr {P : Piece} {B B' : Set Pt} (h : FitP P B)
    (he : ∀ x ∈ int P.a P.b, x ∈ B ↔ x ∈ B') : FitP P B' :=
  ⟨h.1.weaken le_rfl le_rfl (fun x hx ↦ (he x hx).2) fun _ _ ↦ id,
    h.2.weaken le_rfl le_rfl (fun _ _ ↦ id) fun x hx ↦ (he x hx).1⟩

lemma val_append (p q : List Piece) (B : Set Pt) : val (p ++ q) B = val p B ++ val q B :=
  List.map_append

lemma val_congr {p : List Piece} {u w : L} (h : Path p u w) {B B' : Set Pt}
    (he : ∀ x ∈ int u w, x ∈ B ↔ x ∈ B') : val p B = val p B' := by
  refine List.map_congr_left fun P hP ↦ ?_
  have : cut P B = cut P B' := by
    ext x
    exact and_congr_left fun hx ↦ he x (int_mono (h.mem_le hP).1 (h.mem_le hP).2 hx)
  simp only [this]

lemma V.mono_z {p : List Piece} {B : Set Pt} {z z' : ℤ} (h : V p B z) (hz : z ≤ z') : V p B z' :=
  Le.mono h hz

lemma V.mono_set {p : List Piece} {B B' : Set Pt} {z : ℤ} (h : V p B z)
    (hs : ∀ P ∈ p, cut P B' ⊆ cut P B) (h1 : ∀ P ∈ p, FitP P B) (h2 : ∀ P ∈ p, FitP P B') :
    V p B' z := by
  have := Le.map_le p (fun P n ↦ size P.G n (cut P B')) (fun P n ↦ size P.G n (cut P B))
    (fun _ ↦ 0) (fun P hP ↦ Eventually.of_forall fun n ↦ by
      simpa using size_mono (hs P hP) (h1 P hP).small1 (h2 P hP).small2 n) h
  unfold V val
  simpa using this

lemma sum_ind {p : List Piece} {u w : L} (h : Path p u w) (y : Pt) (k : ℤ) [DecidablePred (· ∈ int u w)]
    [∀ P : Piece, DecidablePred (· ∈ int P.a P.b)] :
    (p.map fun P ↦ if y ∈ int P.a P.b then k else 0).sum = if y ∈ int u w then k else 0 := by
  classical
  induction p generalizing u with
  | nil =>
    obtain rfl : u = w := h
    simp [int]
  | cons P p ih =>
    obtain ⟨rfl, h⟩ := h
    rw [List.map_cons, List.sum_cons, ih h]
    have h1 := h.le
    have h2 := P.lt
    simp only [mem_int']
    by_cases a1 : ps y < P.b
    · have a2 : ps y < w := a1.trans_le h1
      simp [a1, a2, not_le.2 a1]
    · have a2 : P.a ≤ ps y := h2.le.trans (not_lt.1 a1)
      simp [a1, a2, not_lt.1 a1]

/-- Adding a point raises the value by one, if the point lies on the path. -/
lemma V_insert {p : List Piece} {u w : L} (h : Path p u w) {B : Set Pt} {y : Pt} (hy : y ∉ B)
    (z : ℤ) [Decidable (y ∈ int u w)] :
    V p (insert y B) (z + if y ∈ int u w then 1 else 0) ↔ V p B z := by
  classical
  have key : ∀ P : Piece, ∀ᶠ n in atTop, size P.G n (cut P (insert y B)) =
      size P.G n (cut P B) + if y ∈ int P.a P.b then 1 else 0 := by
    intro P
    filter_upwards [eventually_gt_atTop y.1] with n hn
    by_cases hP : y ∈ int P.a P.b
    · have : cut P (insert y B) = insert y (cut P B) := by
        ext x; simp only [cut, mem_inter_iff, mem_insert_iff]
        constructor
        · rintro ⟨rfl | h, h'⟩
          exacts [Or.inl rfl, Or.inr ⟨h, h'⟩]
        · rintro (rfl | h)
          exacts [⟨Or.inl rfl, hP⟩, ⟨Or.inr h.1, h.2⟩]
      rw [this, size_insert_of_lt (X := cut P B) (fun h ↦ hy h.1) hn]
      simp [hP]
    · have : cut P (insert y B) = cut P B := by
        ext x; simp only [cut, mem_inter_iff, mem_insert_iff]
        constructor
        · rintro ⟨rfl | h, h'⟩
          exacts [absurd h' hP, ⟨h, h'⟩]
        · exact fun h ↦ ⟨Or.inr h.1, h.2⟩
      rw [this]; simp [hP]
  constructor
  · intro hV
    have := Le.map_le p (fun P n ↦ size P.G n (cut P B)) (fun P n ↦ size P.G n (cut P (insert y B)))
      (fun P ↦ if y ∈ int P.a P.b then -1 else 0) (fun P _ ↦ (key P).mono fun n hn ↦ by
        rw [hn]; split_ifs <;> omega) hV
    rw [sum_ind h y (-1)] at this
    refine Le.mono this ?_
    split_ifs <;> omega
  · intro hV
    have := Le.map_le p (fun P n ↦ size P.G n (cut P (insert y B))) (fun P n ↦ size P.G n (cut P B))
      (fun P ↦ if y ∈ int P.a P.b then 1 else 0) (fun P _ ↦ (key P).mono fun n hn ↦ hn.le) hV
    rw [sum_ind h y 1] at this
    unfold V val
    convert this

lemma V_insert_mem {p : List Piece} {u w : L} (h : Path p u w) {B : Set Pt} {y : Pt} (hy : y ∉ B)
    (hyi : y ∈ int u w) (z : ℤ) : V p (insert y B) (z + 1) ↔ V p B z := by
  classical
  have := V_insert h hy z
  rwa [ite_eq_left hyi] at this

lemma V_insert_notMem {p : List Piece} {u w : L} (h : Path p u w) {B : Set Pt} {y : Pt}
    (hyi : y ∉ int u w) (z : ℤ) : V p (insert y B) z ↔ V p B z := by
  unfold V
  rw [val_congr h (B := insert y B) (B' := B) fun x hx ↦ ?_]
  exact ⟨fun h' ↦ h'.resolve_left fun he ↦ hyi (he ▸ hx), Or.inr⟩

lemma int_bot (u : L) : int ⊥ u = F u := by simp [int, F_bot]

/-- A base over a tiling. -/
structure Base (S : Set Piece) (T : List Piece) (B : Set Pt) : Prop where
  inS : In S T
  path : Path T ⊥ ⊤
  fit : ∀ P ∈ T, FitP P B
  le : ∀ p r, T = p ++ r → V p B 0
  top : ¬ V T B (-1)

/-- `c`, the end of the initial segment `p` of `T`, is the first tight level above `e`. -/
structure IsTop (T : List Piece) (B : Set Pt) (e : Pt) (p r : List Piece) (c : L) : Prop where
  eq : T = p ++ r
  path : Path p ⊥ c
  mem : e ∈ F c
  tight : ¬ V p B (-1)
  first : ∀ p' r' c', T = p' ++ r' → Path p' ⊥ c' → e ∈ F c' → c' < c → V p' B (-1)

/-- `d`, the end of the initial segment `p` of `T`, is the last tight level below `b`. -/
structure IsBot (T : List Piece) (B : Set Pt) (b : Pt) (p r : List Piece) (d : L) : Prop where
  eq : T = p ++ r
  path : Path p ⊥ d
  notMem : b ∉ F d
  tight : ¬ V p B (-1)
  last : ∀ p' r' d', T = p' ++ r' → Path p' ⊥ d' → b ∉ F d' → d < d' → V p' B (-1)

/-- The circuits. -/
def Circ (S : Set Piece) : Set (Set Pt) :=
  {C | ∃ T B e p r c, Base S T B ∧ e ∉ B ∧ IsTop T B e p r c ∧ C = insert e (B ∩ F c)}

/-- The cocircuits. -/
def Cocirc (S : Set Piece) : Set (Set Pt) :=
  {D | ∃ T B b p r d, Base S T B ∧ b ∈ B ∧ IsBot T B b p r d ∧ D = insert b (Bᶜ \ F d)}

/-- Two initial segments of a path are comparable. -/
lemma prefix_total {T p r p' r' : List Piece} (h : T = p ++ r) (h' : T = p' ++ r') :
    (∃ s, p' = p ++ s ∧ r = s ++ r') ∨ ∃ s, p = p' ++ s ∧ r' = s ++ r := by
  rcases List.append_eq_append_iff.1 (h.symm.trans h') with ⟨s, h1, h2⟩ | ⟨s, h1, h2⟩
  · exact Or.inl ⟨s, h1, h2⟩
  · exact Or.inr ⟨s, h1, h2⟩

lemma Path.end_eq {p : List Piece} {u v w : L} (h1 : Path p u v) (h2 : Path p u w) : v = w := by
  induction p generalizing u with
  | nil => exact (show u = v from h1).symm.trans h2
  | cons P p ih => exact ih h1.2 h2.2

lemma length_lt_of_lt {T p r p' r' : List Piece} {u c c' : L} (h : T = p ++ r) (h' : T = p' ++ r')
    (hp : Path p u c) (hp' : Path p' u c') (hlt : c' < c) : p'.length < p.length := by
  rcases prefix_total h h' with ⟨s, rfl, -⟩ | ⟨s, rfl, -⟩
  · obtain ⟨v, h1, h2⟩ := path_append.1 hp'
    have : v = c := by
      exact h1.end_eq hp
    subst this
    exact absurd h2.le (not_le.2 hlt)
  · cases s with
    | nil =>
      rw [List.append_nil] at hp
      exact absurd (hp.end_eq hp') hlt.ne'
    | cons P s => simp

lemma Path.prefix {T p r : List Piece} {u w : L} (hT : Path T u w) (h : T = p ++ r) :
    ∃ v, Path p u v ∧ Path r v w := path_append.1 (h ▸ hT)

lemma Base.exists_top {S : Set Piece} {T : List Piece} {B : Set Pt} (h : Base S T B) (e : Pt) :
    ∃ p r c, IsTop T B e p r c := by
  classical
  have hex : ∃ n, ∃ p r c, p.length = n ∧ T = p ++ r ∧ Path p ⊥ c ∧ e ∈ F c ∧ ¬ V p B (-1) :=
    ⟨_, T, [], ⊤, rfl, by simp, h.path, by rw [F_top]; trivial, h.top⟩
  obtain ⟨p, r, c, h1, h2, h3, h4, h5⟩ := Nat.find_spec hex
  refine ⟨p, r, c, h2, h3, h4, h5, fun p' r' c' h6 h7 h8 h9 ↦ ?_⟩
  by_contra h10
  exact Nat.find_min hex (h1 ▸ length_lt_of_lt h2 h6 h3 h7 h9) ⟨p', r', c', rfl, h6, h7, h8, h10⟩

lemma Base.exists_bot {S : Set Piece} {T : List Piece} {B : Set Pt} (_ : Base S T B) (b : Pt) :
    ∃ p r d, IsBot T B b p r d := by
  classical
  have hex : ∃ n, ∃ p r d, r.length = n ∧ T = p ++ r ∧ Path p ⊥ d ∧ b ∉ F d ∧ ¬ V p B (-1) := by
    refine ⟨_, [], T, ⊥, rfl, rfl, rfl, by rw [F_bot]; simp, fun hV ↦ ?_⟩
    have := le_nil.1 hV
    omega
  obtain ⟨p, r, d, h1, h2, h3, h4, h5⟩ := Nat.find_spec hex
  refine ⟨p, r, d, h2, h3, h4, h5, fun p' r' d' h6 h7 h8 h9 ↦ ?_⟩
  by_contra h10
  have h11 := length_lt_of_lt h6 h2 h7 h3 h9
  have h12 : p.length + r.length = p'.length + r'.length := by
    rw [← List.length_append, ← List.length_append, ← h2, ← h6]
  exact Nat.find_min hex (m := r'.length) (by omega) ⟨p', r', d', rfl, h6, h7, h8, h10⟩

/-- **Exchange.** -/
lemma Base.exchange {S : Set Piece} {T : List Piece} {B : Set Pt} (h : Base S T B) {e b : Pt}
    (he : e ∉ B) (hb : b ∈ B) {p r : List Piece} {c : L} (ht : IsTop T B e p r c) (hbc : b ∈ F c) :
    Base S T (insert e (B \ {b})) := by
  classical
  set B₀ := B \ {b} with hB₀
  have hbB₀ : b ∉ B₀ := fun h ↦ h.2 rfl
  have heB₀ : e ∉ B₀ := fun h ↦ he h.1
  have hB : insert b B₀ = B := by rw [hB₀, insert_sdiff_singleton, insert_eq_of_mem hb]
  refine ⟨h.inS, h.path, fun P hP ↦ ?_, fun q s hq ↦ ?_, fun hV ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := h.fit P hP
    constructor
    · refine (Small.union h1 (small_singleton e)).mono ?_
      rintro x ⟨⟨rfl | hx, hx'⟩, hxi⟩
      exacts [Or.inr rfl, Or.inl ⟨⟨hx.1, hx'⟩, hxi⟩]
    · refine (Small.union h2 (small_singleton b)).mono ?_
      rintro x ⟨⟨hx, hx'⟩, hxi⟩
      by_cases hxb : x = b
      · exact Or.inr hxb
      · exact Or.inl ⟨⟨hx, fun hxB ↦ hx' (Or.inr ⟨hxB, hxb⟩)⟩, hxi⟩
  · obtain ⟨a, ha, -⟩ := h.path.prefix hq
    have h0 : V q (insert b B₀) 0 := hB.symm ▸ h.le q s hq
    by_cases hea : e ∈ int ⊥ a
    · have h1 : V q B₀ (-1) := by
        by_cases hba : b ∈ int ⊥ a
        · exact (V_insert_mem ha hbB₀ hba (-1)).1 (by simpa using h0)
        · rw [int_bot] at hea hba
          have hac : a < c := (notMem_F.1 hba).trans_lt (mem_F.1 hbc)
          have h2 := ht.first q s a hq ha hea hac
          rw [← hB] at h2
          exact (V_insert_notMem ha (by rwa [int_bot]) (-1)).1 h2
      simpa using (V_insert_mem ha heB₀ hea (-1)).2 h1
    · rw [V_insert_notMem ha hea]
      by_cases hba : b ∈ int ⊥ a
      · exact ((V_insert_mem ha hbB₀ hba (-1)).1 (by simpa using h0)).mono_z (by omega)
      · exact (V_insert_notMem ha hba 0).1 h0
  · have hmem : ∀ x : Pt, x ∈ int (⊥ : L) ⊤ := fun x ↦ by rw [int_bot, F_top]; trivial
    have h1 : V T B₀ (-2) := (V_insert_mem h.path heB₀ (hmem e) (-2)).1 (by simpa using hV)
    refine h.top ?_
    rw [← hB]
    simpa using (V_insert_mem h.path hbB₀ (hmem b) (-2)).2 h1

/-- **Orthogonality.** A circuit and a cocircuit do not meet in exactly one point. -/
theorem circ_inter_cocirc {S : Set Piece} (hS : S0 S) {C D : Set Pt} (hC : C ∈ Circ S)
    (hD : D ∈ Cocirc S) (x : Pt) : C ∩ D ≠ {x} := by
  classical
  obtain ⟨T, B, e, p, r, c, hB, heB, htop, rfl⟩ := hC
  obtain ⟨T', B', b, p', r', d, hB', hbB', hbot, rfl⟩ := hD
  intro hx
  have hmemC : ∀ y ∈ insert e (B ∩ F c), y ∈ F c := by
    rintro y (rfl | hy)
    exacts [htop.mem, hy.2]
  have hmemD : ∀ y ∈ insert b (B'ᶜ \ F d), y ∉ F d := by
    rintro y (rfl | hy)
    exacts [hbot.notMem, hy.2]
  have hxCD : x ∈ insert e (B ∩ F c) ∩ insert b (B'ᶜ \ F d) := hx ▸ rfl
  have hdc : d < c := (notMem_F.1 (hmemD x hxCD.2)).trans_lt (mem_F.1 (hmemC x hxCD.1))
  -- on `[d, c)` the set `B + e` is contained in `B' - b + x`
  have hsub : ∀ y ∈ int d c, y ∈ insert e B → y ∈ insert x (B' \ {b}) := by
    intro y hy hyB
    by_contra hcon
    rw [mem_insert_iff, not_or] at hcon
    refine hcon.1 (?_ : y ∈ ({x} : Set Pt))
    rw [← hx]
    refine ⟨hyB.imp id fun h ↦ ⟨h, hy.1⟩, ?_⟩
    by_cases hyb : y = b
    · exact Or.inl hyb
    · exact Or.inr ⟨fun h ↦ hcon.2 ⟨h, hyb⟩, hy.2⟩
  -- so the two tilings have the same pieces on `[d, c)`
  obtain ⟨u, hu1, hu2⟩ := hB'.path.prefix hbot.eq
  have hr' : Path r' d ⊤ := hu1.end_eq hbot.path ▸ hu2
  have hfit : ∀ {T : List Piece} {B : Set Pt}, (∀ P ∈ T, FitP P B) → ∀ {u w : L}, Path T u w →
      LeS (car T) B u w ∧ LeS B (car T) u w := by
    intro T B hf u w hT
    induction T generalizing u with
    | nil =>
      obtain rfl : u = w := hT
      constructor <;> exact small_empty.mono (by simp [int])
    | cons P T ih =>
      obtain ⟨rfl, hT⟩ := hT
      obtain ⟨h1, h2⟩ := ih (fun Q hQ ↦ hf Q (List.mem_cons_of_mem _ hQ)) hT
      obtain ⟨h3, h4⟩ := hf P List.mem_cons_self
      constructor
      · refine (Small.union h1 h4).mono ?_
        rintro y ⟨⟨hy, hyB⟩, hyi⟩
        rw [car_cons] at hy
        rcases hy with hy | hy
        · exact Or.inr ⟨⟨hy, hyB⟩, P.sub hy⟩
        · exact Or.inl ⟨⟨hy, hyB⟩, hT.car_sub hy⟩
      · refine (Small.union h2 h3).mono ?_
        rintro y ⟨⟨hy, hyT⟩, hyi⟩
        rw [car_cons, mem_union, not_or] at hyT
        rw [mem_int'] at hyi
        by_cases hyP : ps y < P.b
        · exact Or.inr ⟨⟨hy, hyT.1⟩, mem_int'.2 ⟨hyi.1, hyP⟩⟩
        · exact Or.inl ⟨⟨hy, hyT.2⟩, mem_int'.2 ⟨not_lt.1 hyP, hyi.2⟩⟩
  have hfitp : ∀ P ∈ p, FitP P B := fun P hP ↦ hB.fit P (by rw [htop.eq]; simp [hP])
  have hfitr' : ∀ P ∈ r', FitP P B' := fun P hP ↦ hB'.fit P (by rw [hbot.eq]; simp [hP])
  have h1 : LeS (car p) (car r') d c := by
    have a1 : LeS (car p) B d c :=
      (hfit hfitp htop.path).1.weaken bot_le le_rfl (fun y _ ↦ id) fun y _ ↦ id
    have a2 : LeS B B' d c := (small_singleton x).mono fun y hy ↦ by
      rcases hsub y hy.2 (Or.inr hy.1.1) with h | h
      · exact h
      · exact absurd h.1 hy.1.2
    have a3 : LeS B' (car r') d c :=
      (hfit hfitr' hr').2.weaken le_rfl le_top (fun y _ ↦ id) fun y _ ↦ id
    exact (a1.trans a2).trans a3
  obtain ⟨q, s, s', rfl, rfl, hq, hs, hs'⟩ := hS.common _ r' p d c ⊤ ⊥ le_rfl
    (in_append.1 (hbot.eq ▸ hB'.inS)).2 (in_append.1 (htop.eq ▸ hB.inS)).1 hr' htop.path bot_le hdc
    le_top h1
  have hTeq : T = s' ++ (q ++ r) := by rw [htop.eq, List.append_assoc]
  have hTeq' : T' = (p' ++ q) ++ s := by rw [hbot.eq, List.append_assoc]
  -- the values on `[d, c)`: at least `0` for `B`, and at least `1` if `e` lies below `d`
  have hlow : ∀ z, V s' B z → ¬ V q B (-1 - z) := fun z hz ↦
    not_le_right hz (by have := htop.tight; rw [V, val_append] at this; simpa using this)
  have hhigh : ∀ z, V (p' ++ q) B' z → V q B' z := fun z hz ↦ by
    have h2 : ¬ Le (val p' B') (-1) := hbot.tight
    exact le_right h2 (by rw [V, val_append] at hz; simpa using hz)
  -- the value of `B' - b` on `[d, c)` is at most `-1`
  have hB'b : V q (B' \ {b}) (-1) := by
    have hins : insert b (B' \ {b}) = B' := by rw [insert_sdiff_singleton, insert_eq_of_mem hbB']
    have hnot : b ∉ B' \ {b} := fun h ↦ h.2 rfl
    by_cases hbi : b ∈ int d c
    · have h2 := hhigh 0 (hB'.le _ s hTeq')
      rw [← hins] at h2
      exact (V_insert_mem hq hnot hbi (-1)).1 (by simpa using h2)
    · have hbc : b ∉ F c := fun h ↦ hbi ⟨h, hbot.notMem⟩
      have h2 := hhigh (-1) (hbot.last _ s c hTeq' (path_append.2 ⟨d, hbot.path, hq⟩) hbc hdc)
      rw [← hins] at h2
      exact (V_insert_notMem hq hbi (-1)).1 h2
  -- hence the value of `B' - b + x` is at most `0`
  have hB'bx : V q (insert x (B' \ {b})) 0 := by
    by_cases hxm : x ∈ B' \ {b}
    · rw [insert_eq_of_mem hxm]; exact hB'b.mono_z (by omega)
    by_cases hxi : x ∈ int d c
    · simpa using (V_insert_mem hq hxm hxi (-1)).2 hB'b
    · exact ((V_insert_notMem hq hxi (-1)).2 hB'b).mono_z (by omega)
  -- and so is the value of `B + e`
  have hfin : ∀ {A A' : Set Pt} (P : Piece), FitP P A → (A \ A').Finite → (A' \ A).Finite →
      FitP P A' := by
    intro A A' P hA h2 h3
    constructor
    · refine (Small.union hA.1 (small_of_finite h3)).mono fun y hy ↦ ?_
      by_cases hyA : y ∈ A
      exacts [Or.inl ⟨⟨hyA, hy.1.2⟩, hy.2⟩, Or.inr ⟨hy.1.1, hyA⟩]
    · refine (Small.union hA.2 (small_of_finite h2)).mono fun y hy ↦ ?_
      by_cases hyA : y ∈ A
      exacts [Or.inr ⟨hyA, hy.1.2⟩, Or.inl ⟨⟨hy.1.1, hyA⟩, hy.2⟩]
  have hBe : V q (insert e B) 0 := by
    refine hB'bx.mono_set (fun P hP y hy ↦ ⟨hsub y ?_ hy.1, hy.2⟩) (fun P hP ↦ ?_) fun P hP ↦ ?_
    · exact int_mono (hq.mem_le hP).1 (hq.mem_le hP).2 hy.2
    · refine hfin P (hB'.fit P (by rw [hTeq']; simp [hP])) ((finite_singleton b).subset ?_)
        ((finite_singleton x).subset ?_)
      · intro y hy
        by_contra hyb
        exact hy.2 (Or.inr ⟨hy.1, hyb⟩)
      · rintro y ⟨rfl | hy, hy'⟩
        exacts [rfl, absurd hy.1 hy']
    · refine hfin P (hB.fit P (by rw [hTeq]; simp [hP])) (by
        rw [sdiff_eq_empty.2 (subset_insert _ _)]; exact finite_empty) ((finite_singleton e).subset ?_)
      rintro y ⟨rfl | hy, hy'⟩
      exacts [rfl, absurd hy hy']
  by_cases hei : e ∈ int d c
  · have h2 : V q B (-1) := (V_insert_mem hq heB hei (-1)).1 (by simpa using hBe)
    exact hlow 0 (hB.le s' _ hTeq) (by simpa using h2)
  · have hed : e ∈ F d := by
      by_contra hed
      exact hei ⟨htop.mem, hed⟩
    have h2 : V q B 0 := (V_insert_notMem hq hei 0).1 hBe
    exact hlow (-1) (htop.first s' _ d hTeq hs' hed hdc) (by simpa using h2)

end CyclicFlats
