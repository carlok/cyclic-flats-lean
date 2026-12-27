# A matroid whose lattice of cyclic flats is [0,1]

**Theorem (ZFC).** There is a matroid on a countable set whose cyclic flats, ordered by inclusion, are isomorphic to the real interval [0,1].

"Matroid" is meant in the sense of Bruhn, Diestel, Kriesell, Pendavingh and Wollan: a set E with a family 𝓘 of subsets such that (I1) ∅ ∈ 𝓘; (I2) 𝓘 is closed under subsets; (I3) if I ∈ 𝓘 is not maximal in 𝓘 and I' ∈ 𝓘 is maximal, then I + x ∈ 𝓘 for some x ∈ I' \ I; (IM) if I ∈ 𝓘 and I ⊆ X ⊆ E, then {J ∈ 𝓘 : I ⊆ J ⊆ X} has a maximal element. Circuits are the minimal dependent sets. A flat is a set F such that no circuit C has |C \ F| = 1. A cyclic flat is a flat that is a union of circuits.

**Sources.** The ideal of Section 1, the simultaneous splitting (Lemma 1), the size function f_n and the deletion argument (Lemmas 2 to 4) come from OpenAI's Lean proof that self-dual uniform matroids on a countable set exist in ZFC (repository openai/math, folder InfiniteMatroid). The transfinite scheme goes back to Bowler and Geschke. Sections 2 to 9 are written for the present statement.

## 1. The ground set, small sets, and a size function

For m ≥ 0 let C_m be the set of all functions from {0,1}^m to {0,1}, and D_m = {0, …, 2^m − 1} × C_m. Let E be the disjoint union of the D_m. The *position* of (i,x) ∈ D_m is i/2^m ∈ [0,1). For reals u < v let [u,v) also stand for the set of points of E with position in [u,v), and F_t for the points with position < t. For e ∈ E and a real t, "e < t" refers to the position of e.

N_m = |D_m| = 2^m · 2^(2^m), D_{<n} = D_0 ∪ … ∪ D_{n−1}, c_n = |D_{<n}|. As N_{m+1} ≥ 4 N_m, we have 2c_n ≤ N_n.

X ⊆ E is *small* if |X ∩ D_m| / N_m → 0. The small sets form an ideal that contains all finite sets. An interval [u,v) with u < v is not small, since |[u,v) ∩ D_m| / N_m → v − u. We write X ⊑ Y on [u,v) if X \ Y is small on [u,v), that is, (X \ Y) ∩ [u,v) is small, and X ≈ Y if X ⊑ Y and Y ⊑ X.

**Lemma 1.** Let 𝒮 be a family of fewer than 2^ℵ₀ sets that are not small. There is H ⊆ E such that S ∩ H and S \ H are not small, for all S ∈ 𝒮.

*Proof.* For t ∈ {0,1}^ω let H_t be the set of all (i,x) ∈ D_m, m ≥ 0, with x(t↾m) = 1. Let S be not small, with |S ∩ D_m| ≥ δN_m for infinitely many m. Suppose there are q different t, with 2^(−q) < δ/2, for each of which S ∩ H_t or S \ H_t is small. Then up to a small set, S lies in the set of points that avoid q sets, each of which is H_t or its complement, one for each of these t. For large m the strings t↾m are different, so this set has exactly 2^(−q) N_m elements in D_m. So |S ∩ D_m| < δN_m for all large m, a contradiction. So each S excludes only finitely many t. All of 𝒮 together exclude at most |𝒮| · ℵ₀ < 2^ℵ₀. Take H = H_t for a t that is not excluded. ∎

**The size function.** Fix an interval [a,b) and T ⊆ [a,b). Let [T] be the set of all X ⊆ [a,b) with X ≈ T. For X ∈ [T] put

- p_n(X) = |X ∩ D_{<n}| − |T ∩ D_{<n}|, e_m(X) = (|X ∩ D_m| − |T ∩ D_m|)/N_m,
- f_n(X) = p_n(X) + c_n ( sup_{m≥n} e_m(X) + inf_{m≥n} e_m(X) ), and g_n(X) = ⌈f_n(X)⌉ ∈ ℤ.

We write g_n^T if T is not clear. Note e_m(X) → 0, and f_n(T) = g_n(T) = 0.

**Lemma 2.** For X, Y ∈ [T]:
(a) If X ⊆ Y then f_n(X) ≤ f_n(Y) and g_n(X) ≤ g_n(Y).
(b) If Y = X + y, y ∉ X, then f_n(Y) = f_n(X) + 1 for all large n, and f_n(Y) ≤ f_n(X) + 1 for all n. The same holds for g_n.
(c) f_n(X)/c_n → 0.
(d) If I ⊆ Y are in [T], then for each n, f_n is continuous on the compact space {X : I ⊆ X ⊆ Y}.

*Proof.* (a) is clear. (b) Let y ∈ D_j. If n > j, then p_n grows by 1 and the e_m with m ≥ n do not change. If n ≤ j, then p_n does not change and the supremum and infimum grow by at most 1/N_j each, so f_n grows by at most 2c_n/N_n ≤ 1. (c) |p_n(X)| ≤ Σ_{m<n} N_m |e_m(X)|, and c_n = Σ_{m<n} N_m → ∞, so p_n(X)/c_n → 0. (d) p_n depends on finitely many points. For I ⊆ X ⊆ Y, e_m(X) lies between e_m(I) and e_m(Y), which tend to 0. So, uniformly in X, the supremum is approximated by max(0, max_{n≤m≤M} e_m(X)) and the infimum by min(0, min_{n≤m≤M} e_m(X)) as M → ∞, since e_m(X) → 0. These depend on finitely many points. ∎

**Lemma 3 (large gaps).** Let h : ω → ℕ with h(n)/c_n → 0. Let I ⊆ Y ⊆ [a,b) with Y \ I not small.
(a) If I ∈ [T], there is B ∈ [T] with I ⊆ B ⊆ Y and g_n(B) ≥ h(n) for all large n.
(b) If Y ∈ [T], there is B ∈ [T] with I ⊆ B ⊆ Y and g_n(B) ≤ −h(n) for all large n.

*Proof.* As h(n) is an integer, it is enough to prove these bounds for f_n. (a) Let ε_n = sup_{m≥n} |e_m(I)|, η_n = (|p_n(I)| + h(n))/c_n + 2ε_n for n ≥ 1, and η̄_n = sup_{m≥n} η_m. By Lemma 2(c) and its proof, η̄_n → 0. Let δ > 0 be such that |(Y \ I) ∩ D_m| ≥ δN_m for infinitely many m, and choose such m₁ < m₂ < … . Let P ⊆ Y \ I have ⌈min(δ, η̄_{m_{k−1}+1}) N_{m_k}⌉ points in D_{m_k} for k ≥ 2, and no others. P is small. Let B = I ∪ P ∈ [T]. Let n be so large that η̄_n ≤ δ and n > m₁, and let m_{k−1} < n ≤ m_k. Then e_{m_k}(B) ≥ −ε_n + min(δ, η̄_{m_{k−1}+1}) ≥ −ε_n + η̄_n, because η̄ is non-increasing. All e_m(B) with m ≥ n are at least −ε_n. So f_n(B) ≥ p_n(I) + c_n(η_n − 2ε_n) ≥ h(n).
(b) Write X^c = [a,b) \ X. Then f_n^{T^c}(X^c) = −f_n^T(X). Apply (a) to Y^c ⊆ I^c. ∎

**Lemma 4 (interpolation).** Let I ⊆ Y be in [T] and L : ω → ℤ. For X ∈ [T] put Λ(X) = liminf_n (g_n(X) − L(n)). If Λ(I) ≤ 0 ≤ Λ(Y), there is B with I ⊆ B ⊆ Y and Λ(B) = 0.

*Proof.* Λ takes values in ℤ ∪ {±∞}, is monotone, and by Lemma 2(b) grows by exactly 1 when a point is added. If Λ(Y) = 0 take B = Y. If Λ(I) is finite, add −Λ(I) points of Y \ I; there are enough of them, since Λ(Y) ≥ 0. Let Λ(I) = −∞ and Λ(Y) ≥ 1. Then Y \ I = {y₀, y₁, …} is infinite. Put f'_n = f_n − L(n), so f'_n(Y) > 0 for all large n, and Λ(X) = liminf ⌈f'_n(X)⌉.

We build Y = X₀ ⊇ X₁ ⊇ … . Let X_j be given, where X_j is Y without finitely many points. If f'_n(X_j) ≤ 0 for some n ≥ j, let X_{j+1} = X_j. Otherwise, by Lemma 2(d) take k such that for all n < j, |f_n(X) − f_n(X')| < 2^{−j} whenever I ⊆ X, X' ⊆ Y agree on {y_i : i < k}. Delete from X_j the points y_i, i ≥ k, one after another in their order, until for the first time some n ≥ j has f'_n ≤ 0. This happens: if all of them were deleted, the remaining set would be I and finitely many points, and Λ of it is −∞, so f'_n < 0 for some n ≥ j; by continuity f'_n < 0 already after finitely many deletions. Let X_{j+1} be the set at that moment. Just before the last deletion f'_n > 0 for all n ≥ j, so f'_n(X_{j+1}) > −1 for all n ≥ j, by Lemma 2(b).

Let B = ⋂ X_j. For each j some n ≥ j has f'_n(B) ≤ f'_n(X_{j+1}) ≤ 0. So Λ(B) ≤ 0. Points were deleted at some stage: otherwise X_j = Y for all j, and f'_n(Y) ≤ 0 for infinitely many n, which is false. Let J be the first such stage and n ≥ J. Consider the last stage j ≤ n with deletions. Then X_{n+1} = X_{j+1}, so f'_n(X_{n+1}) > −1. Later stages j > n change f_n by less than 2^{−j} each. By continuity f'_n(B) ≥ −1 − 2^{−n}, so ⌈f'_n(B)⌉ ≥ −1. So Λ(B) ∈ {−1, 0}. If Λ(B) = −1, add one point of Y \ B, which is not empty since Λ(B) ≠ Λ(Y). ∎

## 2. Pieces and tilings

A *piece* is a triple (a,b,G) with reals 0 ≤ a < b ≤ 1 and G ⊆ [a,b). Let 𝒫 be a set of pieces. A *𝒫-tiling* T consists of *levels* A(T) = {0 = a₀ < a₁ < … < a_k = 1} and pieces (a_{j−1}, a_j, T_j) ∈ 𝒫 for j = 1, …, k. We also write T for the set T₁ ∪ … ∪ T_k. If two tilings share a level s, the pieces of one below s and the pieces of the other above s form a tiling again (*pasting at s*). 𝒫 is a *system* if every piece of 𝒫 occurs in some 𝒫-tiling. Consider:

- **(S)** For all 𝒫-tilings T, T' and u ∈ A(T), v ∈ A(T') with u < v: if T' ⊑ T on [u,v), then u ∈ A(T'), v ∈ A(T), and T and T' have the same pieces between u and v.
- **(D)** The levels of 𝒫-tilings are dense in [0,1]. For every piece (a,b,G) ∈ 𝒫: G is not small on [x,b) for all x ∈ [a,b), and [a,x) \ G is not small for all x ∈ (a,b].

A system is *good* if it has fewer than 2^ℵ₀ pieces and satisfies (S) and (D). Then it has fewer than 2^ℵ₀ tilings. In a system with (D), if c ∈ A(T) and x < c, then T is not small on [x,c); if d ∈ A(T) and x > d, then [d,x) \ T is not small.

**Local copies.** If finitely many consecutive intervals carry pieces of a system 𝒫, then some 𝒫-tiling has exactly these pieces there. Proof: each of them lies in a tiling; paste.

## 3. Adding new pieces

A piece (a,b,G) is *new over* 𝒫 if for every 𝒫-tiling T

- **(N1)** for all d ∈ A(T) ∩ [a,b): G \ T is not small on [d,b);
- **(N2)** for all c ∈ A(T) ∩ (a,b]: T \ G is not small on [a,c).

**Lemma 5.** Let 𝒫 be a system with (S). Let 𝒢 be a finite set of pieces on pairwise disjoint intervals, each new over 𝒫. Then 𝒫' = 𝒫 ∪ 𝒢 satisfies (S).

*Proof.* Let T, T' be 𝒫'-tilings, u ∈ A(T), v ∈ A(T'), u < v and T' ⊑ T on [u,v). We use induction on the number of pieces of T plus the number of pieces of T' that meet [u,v).

*(i) If T' uses G = (a,b,G) ∈ 𝒢 and [a,b) meets [u,v), then T uses G.* Suppose not. As v ∈ A(T') is not inside (a,b), we have b ≤ v; also u < b. Let d be the largest level of T below b. So u ≤ d.
 Suppose d ≥ a. The piece of T that starts at d starts in [a,b) and reaches b. It is not G, and no other member of 𝒢, since the intervals are disjoint. So it is in 𝒫, and some 𝒫-tiling T* has this piece. By (N1) for T*, G \ T is not small on [d,b) ⊆ [u,v). This contradicts T' ⊑ T.
 Suppose d < a. Then d ∈ A(T), a ∈ A(T'), [d,a) ⊆ [u,v), and fewer pieces of T' meet [d,a), as G does not. By induction a ∈ A(T). As d < a < b, this contradicts the choice of d.

*(ii) If T uses G = (a,b,G) ∈ 𝒢 and [a,b) meets [u,v), then T' uses G.* Suppose not. As u ∈ A(T) is not inside (a,b), we have u ≤ a; also a < v. Let c be the smallest level of T' above a. So c ≤ v.
 Suppose c ≤ b. The piece of T' that ends at c contains a in its interval. It is not in 𝒢, for the same reason as before. So it is in 𝒫, and by (N2) for a 𝒫-tiling that has it, T' \ G is not small on [a,c) ⊆ [u,v), a contradiction.
 Suppose c > b. Then b ∈ A(T), c ∈ A(T'), [b,c) ⊆ [u,v), and fewer pieces of T meet [b,c). By induction b ∈ A(T'). As a < b < c, this contradicts the choice of c.

*(iii)* If some G = (a,b,G) ∈ 𝒢 with [a,b) meeting [u,v) is used by T or T', then by both, and u ≤ a < b ≤ v. If u < a, the induction hypothesis for u ∈ A(T), a ∈ A(T') gives u ∈ A(T') and the same pieces between u and a. If b < v, the induction hypothesis for b ∈ A(T), v ∈ A(T') gives v ∈ A(T) and the same pieces between b and v. Together this is the claim.

*(iv)* Otherwise all pieces of T and T' that meet [u,v) are in 𝒫. By local copies there are 𝒫-tilings with these pieces, the first with level u and the second with level v. Apply (S) for 𝒫 to them. The result carries over to T and T', since the levels of a tiling in [u,v] are the ends of its pieces that meet [u,v). ∎

(S) also passes to unions of increasing chains of systems, since a tiling uses finitely many pieces.

**Lemma 6.** Let 𝒫 be a good system. For Y ⊆ E and reals t < c, let big(Y; t,c) mean: some 𝒫-tiling T has c ∈ A(T) and T ⊑ Y on [t,c). For d < t, let small(Y; d,t) mean: some 𝒫-tiling T has d ∈ A(T) and Y ⊑ T on [d,t).
Let a < b and I ⊆ X ⊆ E. Suppose there is no d ∈ [a,b) with small(X; d,b) and no c ∈ (a,b] with big(I; a,c). Then there is a piece (a,b,G) that is new over 𝒫, satisfies the second part of (D), and has I ⊆ G ⊆ X on [a,b). If W ⊆ X is not small on [a,b), we can also have G ∩ W not small.

*Proof.* We make a list of sets that are not small. For each tiling T and d ∈ A(T) ∩ [a,b), X \ T is not small on [d,b). So I \ T is not small there, or (X \ I) \ T is not small there; in the second case put ((X \ I) \ T) ∩ [d,b) on the list. For each T and c ∈ A(T) ∩ (a,b], T \ I is not small on [a,c). So T \ X is not small there, or T ∩ (X \ I) is not; in the second case put T ∩ (X \ I) ∩ [a,c) on the list. If W ∩ I is small on [a,b), put (W \ I) ∩ [a,b) on the list. The list has fewer than 2^ℵ₀ members. Take H from Lemma 1 and G = (I ∪ ((X \ I) ∩ H)) ∩ [a,b). (N1) and (N2) hold, and so does the claim on W. For (D): given x ∈ [a,b), there is a tiling with a level d ∈ [x,b), and (N1) shows that G is not small on [d,b). Given x ∈ (a,b], there is a tiling with a level c ∈ (a,x], and (N2) shows that [a,c) \ G is not small. ∎

By (D), big(∅; t,c) and small(E; d,t) never hold. So for all a < b there is a new piece on [a,b) with the second part of (D) (take I = ∅, X = E). From now on, *new piece* includes the second part of (D).

**Lemma 7.** Let 𝒫 be a good system and Y ⊆ E. Call t ∈ [0,1] *reachable* if [0,t) can be divided into finitely many consecutive intervals with pieces that are in 𝒫 or new over 𝒫, and that are all ⊑ Y. Call t *co-reachable* if [t,1) can be divided in the same way with pieces G that all satisfy Y ⊑ G on their interval. (0 is reachable, 1 is co-reachable.)
(a) There is a largest reachable t₁, and big(Y; t₁,c) holds for no c > t₁. (b) There is a smallest co-reachable t₂, and small(Y; d,t₂) holds for no d < t₂.

*Proof of (a).* *Step 1: if t is reachable and big(Y; t,c), then c is reachable.* Let T be a 𝒫-tiling with c ∈ A(T) and T ⊑ Y on [t,c). Let Δ be the finite set of all d ∈ A(T) ∩ [t,c) with Y ⊑ T on [d,c). Let b = min Δ, or b = c if Δ is empty. So b ∈ A(T). On [b,c) use the pieces of T; they are ⊑ Y. If b = t we are done. Let t < b. By Lemma 6 with I = ∅ and X = Y there is a new piece G ⊆ Y on [t,b), and we are done, unless small(Y; d,b) for some d ∈ [t,b). Suppose this holds, with a tiling T₁, d ∈ A(T₁), Y ⊑ T₁ on [d,b). Then T ⊑ Y ⊑ T₁ on [d,b), d ∈ A(T₁), b ∈ A(T). By (S), d ∈ A(T) and T = T₁ on [d,b). So Y ⊑ T on [d,b). If b < c, also Y ⊑ T on [b,c), as b ∈ Δ. So d ∈ Δ and d < b, which contradicts the choice of b.

*Step 2: the supremum σ of all reachable points is reachable.* Suppose not. Then σ > 0. If small(Y; d,σ) held for no d < σ, Lemma 6 would give a new piece G ⊆ Y on [0,σ), and σ would be reachable. So there is a 𝒫-tiling T₁ with a level d < σ and Y ⊑ T₁ on [d,σ). Take the largest level d of T₁ below σ. There is a reachable t with d < t < σ. Take pieces on [0,t) that show this, and a new piece on [t,1). By Lemma 5, (S) holds for 𝒫 together with the new ones among them. All these pieces form a tiling T₂ with level t. On [d,t), T₂ ⊑ Y ⊑ T₁, with d ∈ A(T₁) and t ∈ A(T₂). By (S), t ∈ A(T₁). This contradicts the choice of d.

*Proof of (b).* *Step 1: if t is co-reachable and small(Y; d,t), then d is co-reachable.* Let T be a tiling with d ∈ A(T) and Y ⊑ T on [d,t). Let Δ be the set of all c ∈ A(T) ∩ (d,t] with T ⊑ Y on [d,c), and b = max Δ, or b = d if Δ is empty. On [d,b) use the pieces of T. If b = t we are done. Let b < t. By Lemma 6 with I = Y and X = E there is a new piece G ⊇ Y on [b,t), and we are done, unless big(Y; b,c) for some c ∈ (b,t]. Suppose this holds with a tiling T₁, c ∈ A(T₁), T₁ ⊑ Y on [b,c). Then T₁ ⊑ Y ⊑ T on [b,c), b ∈ A(T), c ∈ A(T₁). By (S), c ∈ A(T) and T = T₁ on [b,c). So T ⊑ Y on [b,c), and then on [d,c). So c ∈ Δ and c > b, a contradiction.

*Step 2: the infimum τ of all co-reachable points is co-reachable.* Suppose not. Then τ < 1. If big(Y; τ,c) held for no c > τ, Lemma 6 would give a new piece G ⊇ Y on [τ,1). So there is a tiling T₁ with a level c > τ and T₁ ⊑ Y on [τ,c); take the smallest such level c, that is, the smallest level of T₁ above τ. There is a co-reachable t with τ < t < c. Take pieces on [t,1) that show this and a new piece on [0,t); they form a tiling T₂, and by Lemma 5 (S) holds with the new pieces added. On [t,c), T₁ ⊑ Y ⊑ T₂, with t ∈ A(T₂) and c ∈ A(T₁). By (S), t ∈ A(T₁), a contradiction. ∎

**Lemma 8.** Let 𝒫 be a good system and I ⊆ X ⊆ E. There are a good system 𝒫⁺ ⊇ 𝒫 with 𝒫⁺ \ 𝒫 finite, a 𝒫⁺-tiling T and levels t₁ ≤ t₂ of T such that

- T ⊑ I on [0,t₁), and I ⊑ T on [t₁,1);
- T ⊑ X on [0,t₂), and X ⊑ T on [t₂,1).

*Proof.* Let t₁ be the largest reachable point for I over 𝒫, and H₁ the union of pieces that show it. If t₁ = 1, add the new pieces of H₁ and take T = H₁, t₂ = 1. Let t₁ < 1.

E \ I is not small on [t₁,1). Otherwise every 𝒫-tiling T satisfies T ⊑ I on [t₁,1), so big(I; t₁,1), against Lemma 7. By Lemma 6 (with ∅, E, and W = E \ I) there is a new piece G' on [t₁,1) with G' \ I not small. Let 𝒫' be 𝒫 with G' and the new pieces of H₁. By Lemma 5, and since H₁ and G' form a tiling, 𝒫' is a good system.

*Claim: there is no c > t₁ with big(I; t₁,c) over 𝒫'.* Let T' be a 𝒫'-tiling, c ∈ A(T'), c > t₁, T' ⊑ I on [t₁,c). If T' uses G', then t₁ and 1 are its only levels in [t₁,1], so c = 1 and G' ⊑ I, which is false. If not, the pieces of T' from the one that contains t₁ up to c end above t₁, and the new pieces of H₁ end at or below t₁. So these pieces are in 𝒫, and by local copies big(I; t₁,c) holds over 𝒫, against Lemma 7.

Let t₂ be the smallest co-reachable point for X over 𝒫', and H₂ the union of pieces that show it.

*Case t₂ < t₁.* Add to 𝒫' the new pieces of H₂ and, if t₂ > 0, a new piece on [0,t₂). The result 𝒫⁺ is a good system by Lemma 5. It has a tiling T₂ with level t₂ that is H₂ on [t₂,1), and the tiling T₁ made of H₁ and G', with level t₁. On [t₂,t₁), T₁ ⊑ I ⊆ X ⊑ T₂. By (S), t₁ ∈ A(T₂). Let T be T₁ on [0,t₁) and T₂ on [t₁,1). The lemma holds for T with t₁ in the role of both t₁ and t₂.

*Case t₂ = t₁.* Add the new pieces of H₂ and let T be made of H₁ and H₂.

*Case t₁ < t₂.* By Lemma 7(b) there is no d < t₂ with small(X; d,t₂) over 𝒫'. By the claim there is no c ∈ (t₁,t₂] with big(I; t₁,c) over 𝒫'. By Lemma 6 there is a piece G on [t₁,t₂), new over 𝒫', with I ⊆ G ⊆ X there. Add G and the new pieces of H₂; their intervals are disjoint. Let T be made of H₁, G and H₂. On [0,t₁), T ⊑ I ⊆ X. On [t₂,1), I ⊆ X ⊑ T. ∎

## 4. The recursion

Start with the empty system, for which (S) holds trivially. Enumerate ℚ ∩ (0,1) as q₁, q₂, … . For n = 1, 2, … add pieces on [0,q_n) and [q_n,1) that are new over the pieces so far and satisfy the second part of (D). They exist: with I = ∅, X = E, the sets that must be split for (N1) and (N2) are not small, because the earlier pieces satisfy the second part of (D); add to the list all [x,q_n), [0,x), [x,1), [q_n,x) with rational x, and use Lemma 1. The two pieces form a tiling, so we have a system at each step. By Lemma 5 the union satisfies (S). It is a countable good system.

List all pairs (I,X) with I ⊆ X ⊆ E as (I_α, X_α), α < 2^ℵ₀. Apply Lemma 8 at successor steps and take unions at limit steps. The system at stage α has at most |α| + ℵ₀ < 2^ℵ₀ pieces, so it is good. Let 𝒫 be the union of all of them. It is a system with (S) and (D), and:

- **(T)** for all I ⊆ X ⊆ E there are a 𝒫-tiling T and t₁ ≤ t₂ in A(T) as in Lemma 8.

From now on "tiling" means 𝒫-tiling.

## 5. Runs

Let T be a tiling with levels a₀ < … < a_k and pieces T₁, …, T_k. X ⊆ E *fits* T on a set of pieces if X_j := X ∩ [a_{j−1},a_j) ∈ [T_j] for these pieces. Write g_n^j(X) for g_n^{T_j}(X_j).

Functions A : ω → ℤ are considered up to changes at finitely many places; A ≤ A' means A(n) ≤ A'(n) for all large n.

Let X fit T on the pieces r+1, …, k'. The *run* of X from level a_r with start A_r is defined as follows. For i = r+1, r+2, … let

h_i(n) = A_{i−1}(n) + g_n^i(X), λ_i = liminf_n h_i(n) ∈ ℤ ∪ {±∞}.

If λ_i = +∞, the run *overflows* at a_i and stops. Otherwise A_i(n) = min{h_i(m) : M ≤ m ≤ n}, where M is so large that h_i(m) ≥ λ_i for all m ≥ M if λ_i is finite, and M is arbitrary if λ_i = −∞. This does not depend on M (up to finitely many places): if λ_i is finite, then A_i is eventually constant with value λ_i; if λ_i = −∞, the minimum is attained at late places when n is large. A_i is non-increasing with limit λ_i.

If no start is mentioned, the run starts at level 0 with A₀ = 0, and we write λ_a(X) and A_a for a = a_i; λ₀ = 0. If λ_a(X) is finite, the run after a is the run from a with the constant start λ_a(X).

**(R1)** Let X ⊆ X' fit T on the pieces r+1, …, k', and let A_r ≤ A'_r be starts. If the run of X' does not overflow before or at a_i, neither does the run of X, and A_i ≤ A'_i.
**(R2)** If the start is changed from A_r to A_r + z, z ∈ ℤ, then all A_i and λ_i change by z. If a point of piece l is added to X, then A_i and λ_i do not change for i < l and grow by 1 for i ≥ l. (Here ±∞ + z = ±∞. Overflows stay where they are.)

*Proof.* Both by induction on i. (R1): h_i ≤ h'_i, so λ_i ≤ λ'_i < ∞. If λ_i = −∞ and λ'_i is finite, A_i ≤ A'_i since A_i → −∞. In the other cases it follows from the definition with M large. (R2) follows from Lemma 2(b). ∎

**(R3)** If the start is constant, then A_i(n)/c_n → 0 for all i. This follows from Lemma 2(c) by induction: if λ_i is finite, A_i is eventually constant; if λ_i = −∞, then A_i(n) = h_i(m) for some m = m(n) ≤ n with m(n) → ∞, and c_m ≤ c_n.

**Lemma 9 (later pieces).** Let X fit T on the pieces 1, …, k', and suppose its run does not overflow before a_{k'}. Put β_{k'} = 0 and β_{j−1}(n) = inf_{m≥n} (g_m^j(X) + β_j(m)) ∈ ℤ ∪ {−∞} for j = k', …, 2. Then λ_{k'} = liminf_n (h_i(n) + β_i(n)) for 1 ≤ i ≤ k'.

*Proof.* By downward induction on j, each β_j is finite at all n or −∞ at all n. For i = k' the claim is the definition of λ_{k'}. Let it hold for i ≥ 2. Then λ_{k'} = liminf_n (A_{i−1}(n) + u(n)) with u(n) = g_n^i(X) + β_i(n). We have to show that this equals liminf_n (h_{i−1}(n) + inf_{m≥n} u(m)). For large n and m ≥ n, h_{i−1}(n) + u(m) ≥ A_{i−1}(n) + u(m) ≥ A_{i−1}(m) + u(m); this gives "≤". For large m, A_{i−1}(m) = h_{i−1}(n) for some n ≤ m, and we can choose n = n(m) with n(m) → ∞: if λ_{i−1} = −∞ this holds for every choice, and if λ_{i−1} is finite, take the largest n ≤ m with h_{i−1}(n) = λ_{i−1}. So A_{i−1}(m) + u(m) ≥ h_{i−1}(n(m)) + inf_{m'≥n(m)} u(m'); this gives "≥". ∎

**Lemma 10.** Let X ⊆ X' fit T on the pieces 1, …, k'. Suppose the run of X' does not overflow before a_{k'}, and λ_{k'}(X) ≤ 0 ≤ λ_{k'}(X'), where λ_{k'}(X') = +∞ is allowed. Then there is X'' with X ⊆ X'' ⊆ X' and λ_{k'}(X'') = 0.

*Proof.* Replace the pieces X_1, …, X_{k'} of X by those of X' one at a time. Unless one of the sets on the way already has the value 0, there is a step at which λ_{k'} passes from a negative value to a positive one. So we may assume that X and X' differ only in one piece i. For X_i ⊆ Z ⊆ X'_i let X(Z) be the set with Z in this piece. By (R1) its run does not overflow before a_{k'}. By Lemma 9, λ_{k'}(X(Z)) = liminf_n (A_{i−1}(n) + g_n^i(Z) + β_i(n)), where A_{i−1} and β_i do not depend on Z. As λ_{k'}(X') > −∞, β_i(n) is finite for all large n. Apply Lemma 4 with L = −A_{i−1} − β_i. ∎

## 6. Bases, circuits, cocircuits

Let T be a tiling with levels a₀ < … < a_k. A set B ⊆ E is a *base over T* if it fits T on all pieces, its run does not overflow, λ_a(B) ≤ 0 for all levels a, and λ₁(B) = 0 (the value at level 1 = a_k). Levels a with λ_a(B) = 0 are *tight*; 0 and 1 are tight. T itself is a base over T with all levels tight. For a level a that is not tight, A_a ≤ −1.

For a base B over T define:

- for e ∈ E \ B: c = the smallest tight level with e < c, and C(B,e) = (B ∩ F_c) + e. We call c the *top*.
- for b ∈ B: d = the largest tight level with d ≤ b, and D(B,b) = ((E \ B) \ F_d) + b. We call d the *bottom*.

(They depend on T too; we suppress this.) D(B,b) ∩ B = {b}. Let 𝒞 and 𝒟 be the sets of all C(B,e) and D(B,b), for all tilings T and all bases B over T.

**Lemma 11 (exchange).** If e ∉ B and b ∈ C(B,e), b ≠ e, then B − b + e is a base over T.

*Proof.* Remove b first and then add e. By (R2) no overflow occurs, and λ_a changes by [e < a] − [b < a] (and −∞ stays −∞). It grows only if e < a ≤ b. As b < c, such a level a lies strictly between e and c, so it is not tight and λ_a(B) ≤ −1. λ₁ does not change. ∎

**Lemma 12 (O1).** |C ∩ D| ≠ 1 for all C ∈ 𝒞, D ∈ 𝒟.

*Proof.* Let C = C(B,e) with top c, B over T, and D = D(B',b') with bottom d, B' over T'. If d ≥ c, then C ∩ D = ∅. Let d < c. Then C ∩ D = (B + e) \ (B' − b') on [d,c), and C ∩ D ⊆ [d,c). Suppose |C ∩ D| ≤ 1. Then B \ B' is finite on [d,c), so T ⊑ T' on [d,c), with d ∈ A(T') and c ∈ A(T). By (S), d ∈ A(T), c ∈ A(T'), and T, T' have the same pieces between d and c. So the runs of B and B' between d and c are made with the same functions g_n^j. Let A be the function of the run of B at d; A ≤ 0 since λ_d(B) ≤ 0. The run of B' has at d the constant 0, and at c a function A* ≤ 0. The run of B has at c the constant 0.

For ℓ ∈ ℕ with A ≤ −ℓ compare two runs from d to c: that of (B + e) ∩ [d,c) with start A, and that of (B' − b' + x) ∩ [d,c) with start −ℓ, where x ∈ [d,c) is a point with (B + e) ∩ [d,c) ⊆ B' − b' + x (if C ∩ D = ∅, let x be any point of [d,c) outside B' − b'). By (R2) the first ends with the constant [e ≥ d]. The second does not overflow and ends with A* − ℓ − [b' < c] + 1. By (R1),

[e ≥ d] ≤ A*(n) − ℓ − [b' < c] + 1 for large n, that is, ℓ − A*(n) + [e ≥ d] + [b' < c] ≤ 1.

If A is unbounded, take ℓ = 2 and get a contradiction. So A is eventually constant, with value λ_d(B); let ℓ = −λ_d(B). If e < d, then d is a level of T strictly between e and c, so it is not tight for B, and ℓ ≥ 1. If b' ≥ c, then c is a level of T' with d < c ≤ b', so it is not tight for B', and A* ≤ −1. So the left side is at least 2, a contradiction. ∎

## 7. Independent sets

Let 𝓘 be the family of all I ⊆ E that contain no member of 𝒞.

**(A)** Every base B is in 𝓘. If C ∈ 𝒞, C ⊆ B and y ∈ C, then C ∩ D(B,y) = {y}, against (O1).

**(A')** Every C(B,e) ∈ 𝒞 is minimal among the sets that are not in 𝓘: C(B,e) − e ⊆ B, and for b ∈ C(B,e), b ≠ e, C(B,e) − b is contained in the base B − b + e (Lemma 11). So 𝒞 is exactly the set of minimal sets outside 𝓘, and every set outside 𝓘 contains one of them.

**Lemma 13.** Let a = a_{k'} > 0 be a level of a tiling T, and let Z ⊆ F_a fit T on the pieces below a. If the run of Z overflows at or before a, or λ_{a'}(Z) ≥ 1 for some level a' ≤ a, then Z contains a member of 𝒞.

*Proof.* Let a' = a_i be the first level at which the run overflows or λ_{a'}(Z) ≥ 1. The run is fine before, with A_{i−1} ≤ 0. Z_i ≈ T_i is not small by (D). By Lemma 3(b) with I = ∅ and h(n) = n (note n/c_n → 0) there is Z' ⊆ Z_i in [T_i] with g_n(Z') → −∞. Replace Z_i by Z': the value at a' becomes −∞. By Lemma 10 (applied to F_{a'}; the two sets differ only in piece i, and the set found lies between them) there is B_i with Z' ⊆ B_i ⊆ Z_i that gives the value 0 at a'. Let B be Z below a_{i−1}, B_i in piece i, and T above a'. Then B is a base over T, and a' is tight. B_i ≠ Z_i, since the values differ. Take e ∈ Z_i \ B_i. Its top is a', and C(B,e) = (B ∩ F_{a'}) + e ⊆ Z. ∎

**Lemma 14.** Let I ∈ 𝓘 and I ⊆ X ⊆ E. There are a tiling T, a base B over T and a tight level s of B such that I ⊆ B, B ∩ F_s ⊆ X and X \ F_s ⊆ B. Then C(B,x) ⊆ X for all x ∈ X \ B, and J = B ∩ X is a maximal element of {J ∈ 𝓘 : I ⊆ J ⊆ X}. So (IM) holds.

*Proof.* The second sentence: x ∈ X \ B has x < s, so the top c of x is at most s and C(B,x) ⊆ (B ∩ F_s) + x ⊆ X. J ∈ 𝓘 by (A). If x ∈ X \ J, then x ∉ B and C(B,x) ⊆ (B + x) ∩ X = J + x, so J + x ∉ 𝓘.

Take T and t₁ ≤ t₂ from (T) for (I,X), with levels a₀ < … < a_k.

*Step 1: I_j ⊑ T_j for all pieces j.* Above t₁ this is part of (T). Suppose it fails for a piece below t₁, and let j be the first such piece. For the pieces l < j we have T_l ⊑ I_l ⊑ T_l, so I fits T there. By Lemma 13 the run of I up to a_{j−1} does not overflow and has values ≤ 0. We have T_j ∩ I_j ∈ [T_j], and I_j \ T_j is not small. By Lemma 3(a) with h(n) = |A_{j−1}(n)| + n and (R3) there is Z' ∈ [T_j] with Z' ⊆ I_j and g_n(Z') ≥ |A_{j−1}(n)| + n for large n. So the run of (I ∩ F_{a_{j−1}}) ∪ Z' overflows at a_j. By Lemma 13 this subset of I contains a member of 𝒞, a contradiction.

*Step 2: the choice of s.* Call W ⊆ F_a, a a level, *fine at a* if I ∩ F_a ⊆ W ⊆ X, W fits T below a, its run does not overflow, all values at levels ≤ a are ≤ 0, and the value at a is 0. ∅ is fine at 0. Let s be the largest level at which some W is fine, and let B₁ be fine at s. If s = 1, then B = B₁ is as required. Let s < 1. We look at runs from s with start 0; they continue the run of B₁.

*Step 3: if j is a piece above s such that X fits T on all pieces between s and a_{j−1}, and the run of X from s has values ≤ 0 up to a_{j−1}, then X_j ⊑ T_j, and if X_j ∈ [T_j], the run does not overflow at a_j and the value there is ≤ 0.* Suppose not. Let U be B₁ below s, X between s and a_{j−1}, and U_j ⊆ X_j the following set. If X_j ∈ [T_j], then U_j = X_j; by assumption the value at a_j is positive or the run overflows there. If X_j \ T_j is not small, then piece j lies below t₂, so T_j ⊑ X_j. By Step 1, (T_j ∪ I_j) ∩ X_j ∈ [T_j]. By Lemma 3(a) with h(n) = |A_{j−1}(n)| + n, where h(n)/c_n → 0 by (R3), there is U_j ∈ [T_j] with (T_j ∪ I_j) ∩ X_j ⊆ U_j ⊆ X_j such that the run of U overflows at a_j. In both cases U fits T below a_j, I ∩ F_{a_j} ⊆ U ⊆ X, the values of U are ≤ 0 before a_j, and at a_j the value is positive or the run overflows.

 We find W⁰ with I ∩ F_{a_j} ⊆ W⁰ ⊆ U that fits T below a_j and has value ≤ 0 at a_j. If I fits T on all pieces 1, …, j, let W⁰ = I ∩ F_{a_j}; its values are ≤ 0 by Lemma 13. Otherwise there is l ≤ j such that, by Step 1, T_l \ I_l is not small. As U_l ≈ T_l, U_l \ I_l is not small. By Lemma 3(b) there is W_l ∈ [T_l] with I_l ⊆ W_l ⊆ U_l and g_n^l(W_l) ≤ −h(n) for large n, where h(n) = n + Σ_{l<i≤j} |g_n^i(U)|, and h(n)/c_n → 0 by Lemma 2(c). Let W⁰ be U with W_l in place of U_l. In its run A_{l−1} ≤ 0, so A_l(n) ≤ −h(n), and then h_i(n) ≤ −h(n) + Σ_{l<i'≤i} |g_n^{i'}(U)| ≤ −n for l < i ≤ j and large n. So the value at a_j is −∞. (If l = j, this is direct.)

 By Lemma 10 there is W with W⁰ ⊆ W ⊆ U and value 0 at a_j. By (R1) its values before a_j are ≤ 0. So W is fine at a_j > s, a contradiction.

*Step 4: the part above s.* We define X° ⊇ X on [s,1) that fits T there, with run from s without overflow and with values ≤ 0. If X fits T on all pieces above s, let X° = X; by Step 3 (used for one piece after the other) this is right. Otherwise let j be the first piece above s where X does not fit. By Step 3, X_j ⊑ T_j, so T_j \ X_j is not small. So piece j lies above t₂, and X_i ⊑ T_i for all i ≥ j. For i > j let X°_i = X_i ∪ T_i ∈ [T_i]. By Lemma 3(b), applied to X_j ⊆ X_j ∪ T_j, there is X°_j ∈ [T_j] with X_j ⊆ X°_j and g_n^j(X°_j) ≤ −n − Σ_{i>j} |g_n^i(X°)| for large n (Lemma 2(c) allows this). Below a_{j−1} let X° = X, where the values are ≤ 0 by Step 3. As in Step 3 all values from a_j on are −∞.

 Let k be the last piece. [a_{k−1},1) \ X°_k is not small, by (D). By Lemma 3(a) with h(n) = |A_{k−1}(n)| + n, where A_{k−1} belongs to the run of B₁ ∪ X°, there is Y ⊇ X°_k in [T_k] such that the run of B₁ ∪ X° with Y in the last piece overflows at 1. By Lemma 10 (applied to B₁ ∪ X° and this larger set, which differ only in the last piece) there is a set B₂ ⊇ X° on [s,1), equal to X° before a_{k−1}, such that B = B₁ ∪ B₂ has the value 0 at level 1. All other values are ≤ 0. So B is a base over T, s is tight, B ∩ F_s = B₁ ⊆ X, X \ F_s ⊆ B₂, and I ⊆ B₁ ∪ (X \ F_s) ⊆ B. ∎

## 8. The matroid

**Lemma 15 (O2).** Let E = P ⊔ Q ⊔ {e}. There is C ∈ 𝒞 with e ∈ C ⊆ P + e, or D ∈ 𝒟 with e ∈ D ⊆ Q + e.

*Proof.* Take B' and J = B' ∩ P from Lemma 14 for (∅,P). Then take B'' and J'' = B'' ∩ (P + e) from Lemma 14 for (J, P + e). If e ∉ B'', then e ∈ C(B'',e) ⊆ P + e. If e ∈ B'', let D = D(B'',e). As J'' − e ∈ 𝓘 contains J and lies in P, it equals J. Let p ∈ P. If p ∈ J, then p ∈ B'' and p ∉ D. If p ∉ J, then p ∉ B', and C = C(B',p) ⊆ (B' + p) ∩ P = J + p, so C ∩ D ⊆ {p}, and p ∉ D by (O1). So D ⊆ Q + e. ∎

**Lemma 16.** (E,𝓘) is a matroid.

*Proof.* (I1): members of 𝒞 are not empty. (I2) is clear, and (IM) is Lemma 14. (I3): let I ∈ 𝓘 be not maximal, I' ∈ 𝓘 maximal, and suppose I + x ∉ 𝓘 for all x ∈ I' \ I. For such x there is C_x ∈ 𝒞 with x ∈ C_x ⊆ I + x. Let z ∉ I with I + z ∈ 𝓘. Then z ∉ I'. Apply (O2) with P = I and e = z. There is no C ∈ 𝒞 inside I + z, so there is D ∈ 𝒟 with z ∈ D and D ∩ I = ∅. If x ∈ D ∩ I', then x ∉ I, and C_x ∩ D = {x}, against (O1). So D ∩ I' = ∅. As I' is maximal, there is C ∈ 𝒞 with z ∈ C ⊆ I' + z. Then C ∩ D = {z}, against (O1). ∎

## 9. The cyclic flats

Let M = (E,𝓘). By (A') the circuits of M are exactly the members of 𝒞.

**(a)** Let C = C(B,e) ∈ 𝒞 have top c, B over T. For every x < c, C is infinite on [x,c): c is a level of T, so T is not small on [x,c) by (D), and B ≈ T. As C ⊆ F_c, the top c is the supremum of the positions in C, so it depends only on the set C.

**(b)** *F_t is a flat for every t ∈ [0,1].* Suppose a circuit C has C \ F_t = {f}. Its top c satisfies f < c. Take x with f < x < c. By (a), C has points in [x,c). They are not in F_t, since x > f ≥ t, and are different from f. Contradiction.

**(c)** *If a circuit C = C(B,e) has top c, then every flat Z ⊇ C contains F_c.* Let f ∈ F_c \ Z. As B ∩ F_c ⊆ C ⊆ Z, f ∉ B. As c is tight and f < c, the top of C(B,f) is at most c. So C(B,f) ⊆ (B ∩ F_c) + f ⊆ Z + f. This is a circuit with exactly one point outside Z. So Z is not a flat.

**(d)** *F_t is a union of circuits.* Let e < t. There is a tiling T with a level in (e,t]: by (D) if t < 1, and since 1 is a level of every tiling if t = 1. Let c be the smallest level of T above e and d the largest level with d ≤ e. So d ≤ e < c ≤ t. T is a base over T with all levels tight. If e ∉ T, then C(T,e) ⊆ F_c ⊆ F_t is a circuit that contains e. If e ∈ T, by (D) there is f ∈ [d,c) \ T. The circuit C(T,f) = (T ∩ F_c) + f ⊆ F_t contains e.

**(e)** Let Z be a cyclic flat, and let t be the supremum of the tops of the circuits inside Z (t = 0 if Z = ∅). By (c), Z contains F_c for each such top c, and so Z ⊇ F_t. Each circuit with top c is contained in F_c. So Z = F_t.

So the cyclic flats of M are exactly the sets F_t, t ∈ [0,1]. As the positions are dense in [0,1], F_s ⊊ F_t for s < t. So t ↦ F_t is an isomorphism from [0,1] onto the lattice of cyclic flats. ∎
