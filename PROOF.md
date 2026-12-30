# A homogeneous completely metrizable space with a continuous selection for all nonempty closed sets that is not orderable

**Question** (V. Gutev, T. Nogura, *Selection problems for hyperspaces*, Open Problems in Topology II,
2007, Chapter 17, Question 14). "Does there exist a homogeneous metrizable space X such that Sel[F(X)] ≠
∅, but X is not orderable?"

F(X) is the family of nonempty closed subsets of X with the Vietoris topology (subbase: {A : A ⊆ U}, {A :
A ∩ U ≠ ∅}, U open in X). Sel[F(X)] is the set of continuous selections f : F(X) → X, f(A) ∈ A. X is
*homogeneous* if for all a, b ∈ X there is a homeomorphism of X onto X that maps a to b. X is *orderable*
if its topology is the interval topology of a linear order on X, and *suborderable* if it is homeomorphic
to a subspace of an orderable space.

**Theorem 1.** Yes. There is an infinite homogeneous completely metrizable space H with a base of clopen
sets such that F(H) has a continuous selection, dim H > 0, and H is not suborderable. In particular H is
not orderable.

The space is H = Y^ω, where Y is a closed subspace of the space X of [S]. In [S] we proved that F(X) has a
continuous selection, that X is completely metrizable with a base of clopen sets, and that dim X > 0. New
here is a different proof for the selection which also works for countable powers:

**Theorem 2.** Let X be the space of [S]. Then F(Z) has a continuous selection for every nonempty closed
subspace Z of X^ω.

## 1. Selection schemes

For a space Y let 𝒫(Y) be the set of all nonempty subsets of Y with the Vietoris topology. "Near P" means:
for all P' in some neighbourhood of P in 𝒫(Y). So if P ⊆ W and W is open, then P' ⊆ W near P; if P ∩ W ≠ ∅
and W is open, then P' ∩ W ≠ ∅ near P.

(1.1) If K ⊆ Y is clopen and P ∩ K ≠ ∅, then the map P' ↦ P' ∩ K is defined near P and continuous at P.
(If P ∩ K ⊆ W, W open, then P ⊆ W ∪ (Y \ K). If P ∩ K ∩ W ≠ ∅, this holds near P.)

**Definition.** A map σ : 𝒫(Y) → 𝒫(Y) is a *cut* if for every P ∈ 𝒫(Y) there is a clopen set K ⊆ Y such
that σ(P') = P' ∩ K for all P' near P (also for P' = P). In particular σ(P) is a nonempty subset of P, and
σ is continuous by (1.1). A *selection scheme* on Y is a countable family of cuts σ_m (m ∈ ω) with the
following property.

(C) If P_0 ⊇ P_1 ⊇ … are nonempty subsets of Y, and if for every m there are infinitely many n with
P_{n+1} ⊆ σ_m(P_n), then there is a point p ∈ Y such that every neighbourhood of p contains some P_n.

**Lemma 1.** *If Y is Hausdorff, has a base of clopen sets and has a selection scheme, then F(Y) has a
continuous selection.*

Proof. Fix a sequence (m_n) in which every m ∈ ω occurs infinitely often. For A ∈ F(Y) let A_0 = A and
A_{n+1} = σ_{m_n}(A_n) ⊆ A_n. By (C) there is a point p such that every neighbourhood of p contains some
A_n. It is unique: disjoint neighbourhoods of two points cannot contain A_n and A_{n'}, because these sets
are nonempty and one of them contains the other. Let f(A) = p. If p ∉ A, then Y \ A would contain some A_n
⊆ A; so f(A) ∈ A. Continuity: let V be a clopen neighbourhood of f(A) and A_n ⊆ V. For A' ∈ F(Y) let A'_0
= A', A'_1, … be the sequence that belongs to A'. By induction on i there are clopen sets K_0, …, K_{n−1}
such that A'_i = A' ∩ K_0 ∩ … ∩ K_{i−1} near A for all i ≤ n: if this holds for i, then A' ↦ A'_i is
continuous at A by (1.1), so near A the set A'_i is in the neighbourhood of A_i in which the cut σ_{m_i}
is given by one clopen set K_i. So by (1.1) A'_n ⊆ V near A. Then f(A') ∈ V, because otherwise Y \ V would
contain some A'_j. ∎

**Lemma 2.** *(a) If the spaces Y_0, Y_1, … have selection schemes, then the product ∏ Y_j has one. (b) If
Y has a selection scheme and Z ⊆ Y is closed, then Z has one.*

Proof. (a) Let π_j be the projection to Y_j. For a cut σ of the scheme of Y_j let σ^j(P) = {y ∈ P : y_j ∈
σ(π_j P)}. This set is not empty, because σ(π_j P) is a nonempty subset of π_j P. The map P' ↦ π_j P' is
continuous. So if K is the clopen set for σ at π_j P, then σ^j(P') = P' ∩ π_j^{-1}(K) near P, and σ^j is a
cut. All these σ^j together are countably many. Let P_0 ⊇ P_1 ⊇ … be as in (C) for them. For fixed j the
sets Q_n = π_j P_n decrease, and P_{n+1} ⊆ σ^j(P_n) implies Q_{n+1} ⊆ σ(Q_n). So (C) for Y_j gives a point
p_j ∈ Y_j every neighbourhood of which contains some π_j P_n. A basic neighbourhood of p = (p_j) restricts
finitely many coordinates, so it contains some P_n.

(b) Use the same maps for P ⊆ Z, with the clopen sets K ∩ Z. The point p of (C) is in Z, because otherwise
Y \ Z would contain some P_n ⊆ Z. ∎

## 2. A selection scheme on X

**The space.** Let 𝓛 be the set of countable limit ordinals (0 ∉ 𝓛) and S = ω₁ \ 𝓛. A *node* is a finite
word u over S, |u| is its length, x|k is the word of the first k letters of x. Let L_u (u a node) be
pairwise disjoint stationary subsets of 𝓛. For k ∈ ω let C_k = {h + k + 1 : h ∈ 𝓛} ⊆ S. For h ∈ L_u, k =
|u|, let h* = h + k + 1 ∈ C_k. The space X ⊆ ω₁^ω consists of all x ∈ S^ω and of all sequences u^h^h*^t
with u a node, h ∈ L_u, k = |u|, t ∈ (C_k)^ω. (The places are counted from 0, so h stands at place k.) The
topology is that of the product, ω₁ with the order topology.

We use the following facts from [S].

(2.1) For all places i, all d ∈ S and γ < ω₁ the sets {x : x_i = d} and {x : x_i ≤ γ} are clopen in X. So
for every node u the set [u] = {x : x begins with u} is clopen.

(2.2) A point x ∈ X has at most one limit letter. If x_k = h ∈ 𝓛, then h ∈ L_{x|k}, x_{k+1} = h*, and x_i
∈ C_k for all i > k.

(2.3) The sets L_u are disjoint. So a limit letter h determines its node: if x_k = h and y_{k'} = h, then
x|k = y|k'. The sets C_k are pairwise disjoint, and h + k + 1 = h' + k + 1 implies h = h'. So for given k
the code h* determines h.

(2.4) X is completely metrizable, has a base of clopen sets, and contains two disjoint closed sets that
are not separated by a clopen set. This holds for every choice of pairwise disjoint stationary sets L_u;
sections 1–3 of [S] use nothing else about these sets.

For every h ∈ 𝓛 fix ordinals h(0) ≤ h(1) ≤ … < h with supremum h.

**The cuts.** Let P ⊆ X be nonempty and k ∈ ω. We call h ∈ 𝓛 *critical at place k for P* if h ∈ L_u for a
node u with |u| = k, the set B = {x ∈ P : x_k ≤ h} is not empty, and all x ∈ B satisfy x|k = u and x_{k+1}
= h*. There is at most one such h, because h* is the letter x_{k+1} at the points of P with the least
letter x_k (these points are in B).

If h is critical at place k for P, we say that m ∈ ω *ends the delay* (for P and k) if (E1) x_k ≤ h(m) for
some x ∈ P, or (E2) there are i with k+1 < i < m and e ∈ S \ C_k such that x_i = e for all x ∈ B.

T_{k,m}(P) = B, if there is an h critical at place k for P and m does not end the delay; in all other
cases T_{k,m}(P) is the set of all x ∈ P with the least letter x_k.

*Explanation.* Usually we take the least letter. This alone would not give cuts. Example: k = 0, h ∈ L_∅,
P = {p} with p = h^h*^t. Every clopen K ∋ p contains two points c^h*^t and d^h*^t with c, d ∈ S and c < d
< h. The set P' of these two points can be chosen arbitrarily close to P, and P' ∩ K = P' is not the set
of the points of P' with the least letter. If h is critical, then P may be close to sets with such points,
so we do not choose a letter at place k now. We wait until we see that P is not close to a set that
contains a point with the letter h at place k. This happens if P contains a point with a letter far below
h (E1), or if the later letters are already chosen and are not possible after h (E2). If the delay never
ends, the chosen point has the letter h at place k.

(2.5) *The least letter.* Let c be the least letter x_k for x ∈ P. If c ∈ S, then near P the least letter
at place k for P' is c, so the set of the points of P' with the least letter is P' ∩ {x_k = c}. (P ⊆ {x_k
= c} ∪ {x_k > c}, an open set, and P meets the open set {x_k = c}.) If c ∈ 𝓛, then c is critical at place
k for P, by (2.2) and (2.3): the points of P with x_k ≤ c have x_k = c.

**Lemma 3.** *Every T_{k,m} is a cut.*

Proof. Let P be given, c the least letter at place k, M = {x ∈ P : x_k = c}.

*Case 1: some h is critical at place k for P.* Let u be the node of h and B = {x ∈ P : x_k ≤ h}. Then P ⊆
{x_k > h} ∪ {x : x_k ≤ h, x|k = u, x_{k+1} = h*}, an open set, and P meets the open set {x_k ≤ h}. So near
P the same h is critical at place k for P', and the set B for P' is B' = P' ∩ {x_k ≤ h}.

(1a) x_k = c for all x ∈ B, and c ∈ S. Then P ⊆ {x_k > h} ∪ {x_k = c}; near P the same holds for P', and c
is the least letter for P'. So both alternatives in the definition of T_{k,m}(P') give P' ∩ {x_k = c}.

(1b) Otherwise. First, for i > k+1 the letter x_i is not constant on B with a value g ∈ 𝓛. If it were,
then x|i would be the same word for all x ∈ B by (2.3), so x_k would be constant on B, with a value in S
because x has only one limit letter; this is case (1a).

Suppose that m ends the delay for P. Then c ∈ S: if c ∈ 𝓛, then c is critical by (2.5), so c = h; then
(E1) fails since h(m) < h, and (E2) fails, because the points x ∈ M have x_k = h and so x_i ∈ C_k for i >
k. Near P, m ends the delay for P' too: in case (E1) P' meets the open set {x_k ≤ h(m)}; in case (E2) P ⊆
{x_k > h} ∪ {x_i = e}, an open set. So T_{k,m}(P') = P' ∩ {x_k = c} near P by (2.5).

Suppose that m does not end the delay for P. Then x_k > h(m) on P, and this holds near P. Let k+1 < i < m.
If there are y, z ∈ B with y_i < z_i, then near P there are y', z' ∈ B' with y'_i ≤ y_i < z'_i, so x_i is
not constant on B'. If x_i is constant on B with the value e, then e ∈ S as shown above, and e ∈ C_k since
(E2) fails; near P there is x' ∈ B' with x'_i = e ∈ C_k. So near P, (E1) and (E2) fail for P' (only
finitely many i matter), and T_{k,m}(P') = P' ∩ {x_k ≤ h}.

*Case 2: no h is critical at place k for P.* Then c ∈ S by (2.5), and T_{k,m}(P) = M. Near P the points of
P' with the least letter are the points of P' ∩ {x_k = c} by (2.5), and T_{k,m}(P') is the set of these
points except if some g is critical for P' and m does not end the delay; then it is {x ∈ P' : x_k ≤ g}. So
it is enough to show:

(∗) Near P, if g is critical at place k for P', then {x ∈ P' : x_k ≤ g} = P' ∩ {x_k = c}.

Near P the least letter at place k for P' is c, so c ≤ g for such a g, and c ≠ g.

(2a) Some x ∈ M has a limit letter at a place j < k. Then d = x_{k+1} ∈ C_j. Near P there is x' ∈ P' with
x'_k = c and x'_{k+1} = d. If g is critical at place k for P', then d = g* ∈ C_k, but C_j ∩ C_k = ∅. So no
g is critical near P.

(2b) No x ∈ M has a limit letter at a place < k, and there is x ∈ M with d = x_{k+1} ∈ S. Let u = x|k.
Near P there is x' ∈ P' beginning with u^c^d. If g is critical at place k for P', then g ∈ L_u, g* = d and
c < g. There is at most one such g; it depends only on u and d, not on P'. If there is one, it is not
critical for P; since x ∈ P and x_k = c < g, there is y ∈ P with y_k ≤ g such that y|k ≠ u or y_{k+1} ≠ d.
These y form a clopen subset of X; so near P there is such a point in P', and g is not critical for P'. So
no g is critical near P.

(2c) No x ∈ M has a limit letter at a place < k, and x_{k+1} ∈ 𝓛 for all x ∈ M. Fix x ∈ M, let u = x|k and
h = x_{k+1}; so h ∈ L_{u^c}. By (2.3) no y ∈ X has y_k = h, and y_{k+1} = h implies y ∈ [u^c].

Suppose first that there is y ∈ P with y_k ≤ h and y ∉ [u^c]. Then y_k < h and y_{k+1} ≠ h. Choose γ < h
with γ ≥ y_k + k + 1 and, if y_{k+1} < h, also γ ≥ y_{k+1}. Near P there are x', y' ∈ P' with x'_k = c, γ
< x'_{k+1} ≤ h, y'_k ≤ y_k and y'_{k+1} ∉ (γ, h]. (If y_{k+1} < h take {y'_{k+1} ≤ γ}; if y_{k+1} > h take
{y'_{k+1} > h}.) Suppose that g is critical at place k for P'. Then x'_k = c ≤ g, so g + k + 1 = g* =
x'_{k+1} > γ ≥ y_k + k + 1. So g > y_k ≥ y'_k, hence y'_{k+1} = g* = x'_{k+1} ∈ (γ, h], a contradiction.
So no g is critical near P.

Suppose now that P ⊆ {y : y_k > h} ∪ [u^c]. This is an open set, so it contains P' near P. Near P there is
also x' ∈ P' with x'_k = c and x'_{k+1} ≤ h. If g is critical at place k for P', then g < g* = x'_{k+1} ≤
h. So all y ∈ P' with y_k ≤ g are in [u^c] and have y_k = c. This is (∗). ∎

**Lemma 4.** *The cuts T_{k,m} (k, m ∈ ω) form a selection scheme on X.*

Proof. Let P_0 ⊇ P_1 ⊇ … be nonempty subsets of X such that for all k, m there are infinitely many n with
P_{n+1} ⊆ T_{k,m}(P_n). We say that place k is *settled* if for some n all points of P_n have the same
letter at place k.

*Case A: all places are settled.* Let p_k be the common letter at place k (for large n). For every N there
is n such that all x ∈ P_n satisfy x|N = p|N. So every finite part of the sequence p is a finite part of a
point of X. This implies p ∈ X, because (2.2) is a list of conditions each of which concerns finitely many
letters (one condition x_i ∈ C_k for every i > k), and a sequence of countable ordinals that satisfies
them is in X. Every neighbourhood of p contains {x ∈ X : x|N = p|N} for some N, and so it contains some
P_n.

*Case B: place k is not settled.* If P_{n+1} ⊆ T_{k,m}(P_n), then the points of T_{k,m}(P_n) do not all
have the same letter at place k. So there is an h critical at place k for P_n, m does not end the delay,
and P_{n+1} ⊆ {x ∈ P_n : x_k ≤ h}. All points of P_{n+1} have x_{k+1} = h*, so h is the same for all such
n. Let u be the node of h. We obtain:

(i) For all large n and all x ∈ P_n: x|k = u, x_k ≤ h, x_{k+1} = h*.

(ii) For every m there are infinitely many n such that h is critical at place k for P_n and m does not end
the delay; so x_k > h(m) for all x ∈ P_n for large n.

Let i > k+1. Choose n with P_{n+1} ⊆ T_{i,0}(P_n). If a letter g were critical at place i for P_n and
T_{i,0}(P_n) = {x ∈ P_n : x_i ≤ g}, then x|i would be the same for all x ∈ P_{n+1}, and place k would be
settled. So the points of P_{n+1} have the same letter e_i at place i. If e_i ∈ 𝓛, then x|i would be the
same for all x ∈ P_{n+1} by (2.3), and place k would be settled. So e_i ∈ S. By (ii) with m = i+1 there is
n' > n such that m does not end the delay for P_{n'}. As P_{n'} ⊆ P_{n+1}, all points of P_{n'} have x_i =
e_i. So (E2) would hold if e_i ∈ S \ C_k. Hence e_i ∈ C_k.

So p = u^h^h*^(e_{k+2}, e_{k+3}, …) ∈ X. Every neighbourhood of p contains for some M the set of all x ∈ X
with x|k = u, h(M) < x_k ≤ h and x_i = p_i for k < i < M. By (i), (ii) and the definition of e_i this set
contains P_n for large n. ∎

Theorem 2 follows from Lemmas 4, 2 and 1: X^ω is completely metrizable and has a base of clopen sets.

## 3. The space Y and its power

Let Y = {x ∈ X : for all i, if x_i = 0 then x_{i+1} = 0}. By (2.1) Y is closed in X. Let H = Y^ω. So H is
completely metrizable and has a base of clopen sets, and F(H) has a continuous selection by Theorem 2.

(3.1) *The isolated points of Y are dense in Y.* If x ∈ Y has no limit letter, then the points (x|n)^0^0^…
are in Y, are isolated in Y (the points of Y in [(x|n)^0] have only zeros after x|n), and converge to x.
If x_k = h ∈ 𝓛, then replace the letter h by a letter γ+1 < h; the new sequences have no limit letter, are
in Y (0 is not the letter before h, because x ∈ Y, and γ+1 ≠ 0), and converge to x for γ → h.

(3.2) *Y contains an infinite clopen discrete subset.* E = {(n,0,0,…) : n ∈ ω} = {x ∈ Y : x_0 ≤ ω, x_1 =
0} (if x_0 = ω, then x_1 = ω + 1 ≠ 0). This set is clopen in Y, and all its points are isolated.

**Lemma 5.** *H = Y^ω is homogeneous.*

This is a special case of known results. A. Dow and E. Pearl [DP] proved that X^ω is homogeneous for every
first countable Hausdorff space X with a base of clopen sets (so we could also take H = X^ω). For spaces
with a dense set of isolated points there are earlier results of D. B. Motorov [Mo] and T. Terada [T]; the
theorem of Terada covers Y. See also A. Medini [Me]. We give a short proof of this kind, which is also the
one in the Lean file. It uses only that Y is a first countable Hausdorff space with a base of clopen sets
and (3.1), (3.2). We write A ≅ B for homeomorphic spaces, ⊕ for the disjoint sum, and ω for the discrete
space ω.

(a) If d_0, …, d_{n−1} are isolated points of Y, then {y ∈ H : y_i = d_i for i < n} is a clopen subset of
H homeomorphic to H. Also H ≅ Y × H.

(b) H ≅ ω × H: By (3.2) Y ≅ ω ⊕ R, so H ≅ (ω × H) ⊕ T with T = R × H. For all spaces A, T we have: if A ≅
(ω × A) ⊕ T, then ω × A ≅ (ω × ω × A) ⊕ (ω × T) ≅ (ω × A) ⊕ (ω × T), so A ≅ (ω × A) ⊕ (ω × T) ⊕ T ≅ (ω ×
A) ⊕ (ω × T) ≅ ω × A.

(c) *Every nonempty clopen C ⊆ H is homeomorphic to H.* By (3.1) and (a) C contains a clopen set Q ≅ H.
Let R = C \ Q and C' = H \ C. Then Q ≅ H ≅ ω × H ≅ (ω × C) ⊕ (ω × C'). As ω × C ≅ (ω × Q) ⊕ (ω × R), we
have (ω × C) ⊕ R ≅ ω × C. So C ≅ Q ⊕ R ≅ (ω × C) ⊕ (ω × C') ⊕ R ≅ (ω × C) ⊕ (ω × C') ≅ ω × H ≅ H.

(d) Let a, b ∈ H. H is first countable, has a base of clopen sets and no isolated points (Y has more than
one point). So there are clopen sets H = A_0 ⊋ A_1 ⊋ … that form a neighbourhood base at a, and H = B_0 ⊋
B_1 ⊋ … at b. By (c) there are homeomorphisms φ_n : A_n \ A_{n+1} → B_n \ B_{n+1}. The union of all φ_n
and {(a,b)} is a homeomorphism of H onto H that maps a to b. ∎

**Lemma 6.** *Y contains two disjoint closed sets that are not separated by a clopen set.*

Proof. For a node u let u⁺ be the node with the letters 1 + u_i. (1 + n = n + 1 for finite n, and 1 + α =
α for α ≥ ω.) Let L'_u = L_{u⁺}, and let X' be the space of section 2 for the sets L'_u; they are again
pairwise disjoint and stationary. The map ξ ↦ 1 + ξ is an order isomorphism of ω₁ onto [1, ω₁), maps S
onto S \ {0} and fixes all ordinals ≥ ω, so all limit letters, all codes and all letters in the sets C_k.
The map u ↦ u⁺ is a bijection of the nodes onto the nodes without the letter 0. So the map φ(x)_i = 1 +
x_i is a homeomorphism of X' onto the set of all y ∈ X in which the letter 0 does not occur; the word
before a limit letter changes from u to u⁺. This set is closed in X and contained in Y. By (2.4) X'
contains two disjoint closed sets that are not separated by a clopen set. Their images in Y have the same
property. ∎

The map y ↦ (y, q, q, …), q ∈ Y fixed, embeds Y as a closed set into H. So H also contains two disjoint
closed sets that are not separated by a clopen set, and dim H > 0.

**Lemma 7.** *Let W be a Hausdorff space with a base of clopen sets that contains a sequence q_n → q with
q_n ≠ q. If W^ω is homeomorphic to a subspace of a linearly ordered space, then any two disjoint closed
subsets of W are separated by a clopen set.*

(This also follows from the known fact that in a totally disconnected suborderable space any two disjoint
closed sets are separated by a clopen set, see S. Purisch [P, Proposition 2.3], as quoted in [G]. We give
a direct proof, which is the one in the Lean file.)

Proof. Let W^ω ⊆ Z, where Z is linearly ordered with the interval topology. For y ∈ W let e(y) = (y, q, q,
q, …), e_n(y) = (y, q_n, q, q, …) and F_n = {e_n(y) : y ∈ W}. Then e is an embedding of W into Z, e_n(y) →
e(y) for n → ∞, and e(y) is not in the closure of F_n in Z, because F_n is closed in W^ω and does not
contain e(y). We order W by: y < y' if e(y) < e(y').

Let A, B ⊆ W be disjoint closed sets. We call G ⊆ W *good* if there is a clopen set C ⊆ W with A ∩ G ⊆ C
and C ∩ B = ∅. Subsets of good sets and unions of two good sets are good. We have to show that W is good.

(a) Let G be clopen and let f : G → I be locally constant. If all sets f^{-1}(i) are good, then G is good.
(If C_i is the clopen set for f^{-1}(i), take C = ⋃_i C_i ∩ f^{-1}(i). C is open, and G \ C = ⋃_i
f^{-1}(i) \ C_i is open.)

(b) In (b)–(e) the words "convex" and "between" refer to this order of W. Every y ∈ W has a convex good
neighbourhood. If y ∉ A, then W \ A is a good neighbourhood; if y ∈ A, then there is a clopen C ∋ y with C
∩ B = ∅, and C is good. Every neighbourhood of y in W contains e^{-1}(O) for a convex open set O ∋ e(y).

(c) Put y ~ y' if the set of all w between y and y' (y and y' included) is good. This is an equivalence
relation, and by (b) its classes are open. So they are clopen, and by (a) it is enough to show that every
class K is good.

(d) *Claim. There is a locally constant function f on K such that for every w ∈ K there is w⁺ ∈ K with w'
≤ w⁺ for all w' ∈ K with f(w') = f(w).* If K has a largest element, a constant function works. Otherwise
let w ∈ K. Choose w < w' < m in K. Since e_n(w') → e(w'), there are n and z ∈ F_n with e(w) < z < e(m).
Let N(w) be the least n such that e(w) < z < e(m) for some z ∈ F_n and m ∈ K. Put f(w) = (N(w), {z ∈
F_{N(w)} : z < e(w)}).

f is locally constant: let N = N(w). As e(w) is not in the closure of F_0 ∪ … ∪ F_N, there is a convex
neighbourhood O of e(w) that does not meet this set. If e(w') ∈ O, then the points of F_n, n ≤ N, that lie
below (above) e(w') are those that lie below (above) e(w). So N(w') = N(w) and f(w') = f(w).

Now let z ∈ F_{N(w)} and m ∈ K with e(w) < z < e(m). If f(w') = f(w), then z < e(w') does not hold,
because z < e(w) does not hold. So e(w') ≤ z < e(m), and w⁺ = m is as claimed.

(e) By the claim for the opposite order there is a locally constant function g on K such that for every w
∈ K there is w⁻ ∈ K with w⁻ ≤ w' for all w' ∈ K with g(w') = g(w). If (f,g)(w') = (f,g)(w), then w⁻ ≤ w' ≤
w⁺. As w⁻ ~ w⁺, the set of these w' is good. By (a) K is good. ∎

**Proof of Theorem 1.** H = Y^ω is completely metrizable, has a base of clopen sets, F(H) has a continuous
selection (Theorem 2), dim H > 0 (Lemma 6), and H is homogeneous (Lemma 5). The points 1^1^…^1^0^0^… ∈ Y
with n letters 1 converge to the point 1^1^1^… ∈ Y. So if H were suborderable, any two disjoint closed
subsets of Y would be separated by a clopen set by Lemma 7. This contradicts Lemma 6. ∎

## 4. Remarks

- The chapter of Gutev and Nogura explains the question (p. 167–168): a homogeneous metrizable space X
  with a continuous selection for F(X) has a base of clopen sets; if X is also separable, then X is
  strongly zero-dimensional and orderable; and an orderable metrizable space with a base of clopen sets is
  strongly zero-dimensional. Conversely, a strongly zero-dimensional metrizable space is orderable (H.
  Herrlich [He]). By a theorem of J. van Mill, J. Pelant and R. Pol a metrizable space X with a continuous
  selection for F(X) is completely metrizable. A completely metrizable space with a base of clopen sets
  that is strongly zero-dimensional has a continuous selection (Choban; Engelking, Heath, Michael). So an
  example must have dim > 0, and then it is not separable. Our space H has weight ℵ₁.
- H ≅ H^ω. So F(H^ω) has a continuous selection as well.
- Where is the disjointness of the sets L_u used? Only in (2.3): a limit letter determines the word before
  it.

## 5. The Lean file

The file `HomogeneousSelection.lean` contains complete proofs of Theorem 1, including all facts
(2.1)–(2.4). It begins with the parts of the file of [S] that are needed, and the rest follows this text:
`HasScheme` is the definition of a selection scheme, `HasScheme.hasSelection` is Lemma 1, `HasScheme.pi`
and `HasScheme.of_isClosedEmbedding` are Lemma 2, `isCut_letterCut` is Lemma 3, `shrinks_letterCut` is
Lemma 4, `homogeneous_pow` is Lemma 5, `not_stronglyZeroDimensional_zeroSpace` is Lemma 6,
`stronglyZeroDimensional_of_order_pow` is Lemma 7 (without the assumption that W has a base of clopen
sets), `homogeneous_example` is Theorem 1, `question_14` is the answer to the question, and
`powers_of_space` and `hasSelection_of_closed_power` are Theorem 2. There dim H > 0 is written as: H
contains two disjoint closed sets that are not separated by a clopen set.

## References

- [S] *A space of positive dimension with a continuous selection for all nonempty closed subsets*,
  https://github.com/m5991/closed-set-selection-positive-dimension, 30 December 2026. Fact (2.1) is (1.1)
  of [S]; (2.2) and (2.3) follow from the definition of X in section 1 of [S] and from (1.3) there; (2.4)
  is (1.2), section 2 and (3.3) of [S].
- [DP] A. Dow, E. Pearl, *Homogeneity in powers of zero-dimensional first-countable spaces*, Proc. Amer.
  Math. Soc. 125 (1997), 2503–2510.
- [G] V. Gutev, *Extension of hyperspace selections*, arXiv:2310.19085 (2023, version 2 of 2024).
- [He] H. Herrlich, *Ordnungsfähigkeit total-diskontinuierlicher Räume*, Math. Ann. 159 (1965), 77–80.
- [Me] A. Medini, *Products and h-homogeneity*, Topology Appl. 158 (2011), 2520–2527, arXiv:0911.1023.
- [Mo] D. B. Motorov, Russian Math. Surveys 44:6 (1989), 190–191.
- [P] S. Purisch, *The orderability and suborderability of metrizable spaces*, Trans. Amer. Math. Soc. 226
  (1977), 59–76.
- [T] T. Terada, *Spaces whose all nonempty clopen subspaces are homeomorphic*, Yokohama Math. J. 40
  (1993), 87–93.

We know [Mo] and [T] only from [Me], and [He] and [P] only from [G].
