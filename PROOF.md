# Proof

Strings have length ℓ over the symbols 0, 1, …, n − 1. The distance d(x, y) is the number of places where x and y differ. An **odd collection** is a set of strings with all pairwise distances odd, and f(ℓ, n) is the largest size of one. Put

&nbsp;&nbsp;&nbsp;&nbsp;ε(ℓ) = 1, 2, −1, 0 for ℓ ≡ 0, 1, 2, 3 (mod 4).

> **Theorem.**
>
> - **(a)** f(ℓ, n) ≥ ℓ(n − 2) + ε(ℓ) for all n ≥ 4 and ℓ ≥ 1 with ℓ ≠ 2.
> - **(b)** f(ℓ, n) ≤ ℓ(n − 2) + 2 for every even n.
> - **(c)** If n is a multiple of 4, then f(ℓ, n) ≤ ℓ(n − 2) + 1 for ℓ ≡ 0 and f(ℓ, n) ≤ ℓ(n − 2) for ℓ ≡ 2, 3 (mod 4).
> - **(d)** If ℓ ≥ 3 and n > ℓ² · 4^(ℓ−1), then f(ℓ, n) ≤ ℓ(n − 2) + 2 for odd ℓ and f(ℓ, n) ≤ ℓ(n − 2) + 1 for even ℓ.

So f(ℓ, n) = ℓ(n − 2) + ε(ℓ) in these cases: ℓ ≡ 1 with n ≥ 4 even or n large, ℓ ≡ 0 with n a multiple of 4 or n large, and ℓ ≡ 3 with n a multiple of 4.

Parts (a), (b) and (c) are checked by Lean in [`lean/XorPower.lean`](lean/XorPower.lean). Part (d) is not.

| On this page | In the Lean file |
|---|---|
| (a) | `lower`, `lower_two` |
| (b) | `upper_even` |
| (c) | `upper` |
| exact values for multiples of 4 | `main`, `remainder_two` |
| exact values for ℓ ≡ 1 and even n | `remainder_one` |
| n = 4, every ℓ | `four_symbols` |

---

## 1. The construction

In the tables below, * stands for every symbol from a given range, one string for each.

**The gadget.** Let G consist of 0000 and the strings \*101, 0\*11, 10\*1, 000\* with \* = 2, …, n − 1. These are 4(n − 2) + 1 strings of length 4. Comparing the few types of pairs shows that all distances are odd, and that 1111 is at **even** distance from every string of G.

**The step.** Let S be an odd collection of length ℓ and s₀ one of its strings. Then

&nbsp;&nbsp;&nbsp;&nbsp;S′ = { g s₀ : g ∈ G } ∪ { 1111 s : s ∈ S, s ≠ s₀ }

is an odd collection of length ℓ + 4. Two strings of the first kind are at distance d(g, g′), two of the second kind at distance d(s, s′), and strings of different kinds at distance d(g, 1111) + d(s₀, s), which is even plus odd. So |S′| = |S| + 4(n − 2).

**Starting collections.**

| ℓ | Strings | Size |
|---|---|---|
| 0 | the empty string | 1 |
| 1 | all n symbols | n = (n − 2) + 2 |
| 3 | \*01, 1\*0, 01\* with \* ≥ 2 | 3(n − 2) |
| 6 | 021022, 210120, 022221, 122200, 002210 and \*01200, 2\*0120, 12\*222, 202\*12, 1000\*1, 20121\* with \* ≥ 3 | 6(n − 3) + 5 = 6(n − 2) − 1 |

Applying the step repeatedly gives (a). ∎

For n = 4 and ℓ ≡ 2 one can start from 00, 01, 02, 03 instead and gets 2ℓ strings.

---

## 2. The upper bound for even n

Let V be the space of 0/1 vectors with ℓ blocks of n entries, with addition modulo 2. Write |v| for the number of 1s in v, and u·v for the number of common 1s modulo 2. A string x becomes the vector with a single 1 in each block, at the position of its symbol. For two strings, the number of common 1s is ℓ − d(x, y).

Let b, x₁, …, x_K be an odd collection, and let vᵢ = xᵢ + b. Counting place by place,

- every block of vᵢ has an even number of 1s,
- |vᵢ| = 2 d(xᵢ, b), so |vᵢ| ≡ 2 (mod 4),
- vᵢ·vⱼ ≡ d(xᵢ, xⱼ) + d(xᵢ, b) + d(xⱼ, b) ≡ 1 for i ≠ j, and vᵢ·vᵢ = 0.

Let 1ⱼ be the vector whose j-th block is all 1s. If n is even, 1ⱼ is orthogonal to every vector with even blocks, and it has even blocks itself.

**Lemma 1.** Let n and K be even. Then the 2^(K+ℓ) sums Σ_{i∈T} vᵢ + Σ_{j∈A} 1ⱼ, for T ⊂ {1, …, K} and A ⊂ {1, …, ℓ}, are all different.

*Proof.* The product of such a sum with vᵢ is |T| if i ∉ T and |T| − 1 if i ∈ T. If |T| is even, the products equal to 1 are exactly those with i ∈ T. If |T| is odd, they are exactly those with i ∉ T. Since K is even, the number of products equal to 1 is even in the first case and odd in the second, so the products tell us which case holds and what T is. Then Σ_{j∈A} 1ⱼ is known too, and it determines A. ∎

There are 2^(ℓ(n−1)) vectors with even blocks. So K + ℓ ≤ ℓ(n − 1), which means K ≤ ℓ(n − 2) for even K, and K ≤ ℓ(n − 2) + 1 in general. The collection has K + 1 strings. This proves (b). ∎

---

## 3. Multiples of 4

Let n = 4k. For a vector v with even blocks put Q(v) = |v|/2 modulo 2. Since |u + v| = |u| + |v| − 2 · (number of common 1s),

&nbsp;&nbsp;&nbsp;&nbsp;Q(u + v) = Q(u) + Q(v) + u·v (mod 2).

Here Q(vᵢ) = 1 and Q(1ⱼ) = 0, so a sum as in Lemma 1 has Q = t + t(t − 1)/2 = t(t + 1)/2 (mod 2) with t = |T|.

**ℓ ≡ 2 or 3.** Suppose there are more than ℓ(n − 2) strings. Take K = ℓ(n − 2) of the vectors vᵢ. By Lemma 1 the sums now run through *all* vectors with even blocks, each exactly once. Add up (−1)^Q over these vectors in two ways.

*Block by block.* One block contributes Σ (−1)^(|w|/2) over all w of n bits with |w| even. This is the real part of (1 + i)^(4k) = (−4)^k. So the total is (−4)^(kℓ).

*Through the sums.* The total is 2^ℓ · C with C = Σₜ C(K, t) (−1)^(t(t+1)/2) = Re (1 + i)^K − Im (1 + i)^K.

| ℓ | K = ℓ(4k − 2) | C | 2^ℓ · C |
|---|---|---|---|
| 4e | 4(kℓ − 2e) | (−4)^(kℓ−2e) | (−4)^(kℓ) |
| 4e + 1 | 4(kℓ − 2e − 1) + 2 | −2 · (−4)^(kℓ−2e−1) | (−4)^(kℓ) |
| 4e + 2 | 4(kℓ − 2e − 1) | (−4)^(kℓ−2e−1) | **−** (−4)^(kℓ) |
| 4e + 3 | 4(kℓ − 2e − 2) + 2 | −2 · (−4)^(kℓ−2e−2) | **−** (−4)^(kℓ) |

In the last two rows the two totals differ in sign. So there are at most ℓ(n − 2) strings.

**ℓ ≡ 0.** Suppose there are ℓ(n − 2) + 2 strings, which gives vectors v₀, v₁, …, v_K with K = ℓ(n − 2). As before, v₀ is a sum Σ_{i∈T} vᵢ + Σ_{j∈A} 1ⱼ. Its product with every vᵢ is 1, so by the proof of Lemma 1 either all i are in T or none are. In both cases |T| is a multiple of 4, because K is. Hence Q(v₀) = t(t + 1)/2 = 0. But Q(v₀) = 1, a contradiction. This proves (c). ∎

---

## 4. Large n

Let S be an odd collection with ℓ ≥ 3 and n > ℓ² · 4^(ℓ−1). Regard its strings as vectors in V, as in Section 2, now without subtracting b. For x, y ∈ S

&nbsp;&nbsp;&nbsp;&nbsp;x·y = ℓ − 1 if x ≠ y, and x·x = ℓ (mod 2).

**The vectors in S are independent.** Suppose the vectors in a non-empty T ⊂ S add up to 0. Taking the product with one of them gives (ℓ − 1)|T| + 1 = 0. This is impossible for odd ℓ, and for even ℓ it makes |T| odd. But the sum of T has |T| ones in each block, counted modulo 2, so |T| is even.

Let W be the span of S and W^⊥ the space of all vectors orthogonal to S. Then D = dim W^⊥ = ℓn − |S|. We want D ≥ 2ℓ − 2 for odd ℓ and D ≥ 2ℓ − 1 for even ℓ. Suppose not. Then D ≤ 2ℓ − 2 in any case.

**Symbols that behave alike.** Write e(i, a) for the vector with a single 1, in block i at symbol a. Fix a place i. A basis of W^⊥ gives each symbol a in place i a pattern of D bits, so at least n/2^D symbols have the same pattern. Let Aᵢ be such a set of symbols. It has more than one element, because n > 2 · 2^D. For a, b ∈ Aᵢ the vector e(i, a) + e(i, b) is orthogonal to W^⊥, so it lies in W, and

&nbsp;&nbsp;&nbsp;&nbsp;e(i, a) + e(i, b) = Σ_{x∈X} x for some X ⊂ S.

Each block of the left side has an even number of 1s, so |X| is even. Taking the product with y ∈ S shows that y has a or b in place i exactly when y ∈ X. (The product on the right is (ℓ − 1)|X|, plus 1 if y ∈ X.) So X consists of the strings with a in place i, called R(a), together with those with b in place i. Hence

&nbsp;&nbsp;&nbsp;&nbsp;zᵢ = e(i, a) + Σ_{x∈R(a)} x is the same vector for all a ∈ Aᵢ.

**Properties of zᵢ.**

1. *Block i of zᵢ is 0, and |R(a)| is odd.* Block i of zᵢ is (1 + |R(a)|) · e(i, a). This is the same for different a only if it is 0.
2. *Every other block of zᵢ has an odd number of 1s,* because |R(a)| is odd.
3. *zᵢ·y = ℓ − 1 for every y ∈ S.* Indeed e(i, a)·y is 1 exactly if y ∈ R(a), and the sum contributes (ℓ − 1)|R(a)|, plus 1 if y ∈ R(a).
4. *Each block of zᵢ has at most ℓ · 2^D ones.* If block k has s ones, each of these symbols occurs in R(a), so |R(a)| ≥ s for all a ∈ Aᵢ. The sets R(a) are disjoint, so s · n/2^D ≤ |S| ≤ ℓn.

**Two families in W^⊥.** By property 3, all zᵢ + zⱼ lie in W^⊥. So do all 1ⱼ + 1ₖ, because 1ⱼ·x = 1 for every string. Together they span the sums

&nbsp;&nbsp;&nbsp;&nbsp;Σ_{i∈I} zᵢ + Σ_{j∈J} 1ⱼ with |I| and |J| even.

Such a sum is 0 only if I and J are empty. If j ∈ J, then block j of Σ_{i∈I} zᵢ consists of n ones, but by property 4 it has at most ℓ · ℓ2^D ≤ ℓ² · 4^(ℓ−1) < n ones. So J is empty. Then block j of Σ_{i∈I} zᵢ has, modulo 2, |I| ones if j ∉ I and |I| − 1 ones if j ∈ I. This is 0 for all j only if I is empty.

So these sums form a space Z ⊂ W^⊥ of dimension 2(ℓ − 1), and D ≥ 2ℓ − 2. For odd ℓ this is what we wanted.

**Even ℓ.** Now D = 2ℓ − 2 and W^⊥ = Z. Let u = 1₁ + … + 1_ℓ, the vector of all ones. Its product with a vector is the number of 1s of that vector, modulo 2. This is 2n = 0 for 1ⱼ + 1ₖ. For zᵢ + zⱼ it is also 0, because exactly the blocks i and j have an odd number of 1s. So u is orthogonal to W^⊥, and therefore u = Σ_{x∈T} x for some T ⊂ S. The product with y ∈ S is ℓ = 0 on the left, and |T|, plus 1 if y ∈ T, on the right. As u ≠ 0, T is not empty, so |T| is odd and every y ∈ S is in T. Thus |S| = |T| is odd. But |S| = ℓn − (2ℓ − 2) is even, a contradiction. This proves (d). ∎

---

## 5. Length 3

For ℓ = 3 and every n ≥ 4 the maximum is f(3, n) = 3n − 6. Distances are 1 or 3. If d(x, y) = d(y, z) = 1, then x and z differ in at most two places, so in exactly one, or x = z. Hence "distance at most 1" splits the collection into classes. All strings of a class differ only in one place, and strings of different classes differ in all three places. A class with m strings uses m symbols in one place and one symbol in each of the other two, and different classes use different symbols. With c classes this gives |S| + 2c ≤ 3n. For c ≥ 3 we get |S| ≤ 3n − 6. For c = 2 we get at most 2n − 2, for c = 1 at most n, and neither exceeds 3n − 6. The collection in Section 1 has this size. ∎

---

## 6. Earlier work on four symbols

For n = 4, identify the symbols with the elements of the field with four elements, and let q(x) be the number of non-zero entries of x, modulo 2. This is a quadratic form in 2ℓ variables over the field with two elements, and d(x, y) is odd exactly when q(x − y) = 1. So f(ℓ, 4) is a clique number of the kind studied by N. Lorenz and M. C. Zimmermann, [Cliques in representation graphs of quadratic forms](https://arxiv.org/abs/2306.07108) (2023), Theorem A. Their table gives the values above for ℓ ≡ 0, 1, 2 (mod 4). For ℓ ≡ 3 the table in the arXiv version gives 2ℓ − 1, while the true value is 2ℓ. For example, 000, 001, 002, 113, 123, 133 are 6 strings of length 3. I have not compared this with the published version of the paper.

---

## 7. What is still open

- ℓ ≡ 2 (mod 4), ℓ ≥ 6, n ≥ 8 a multiple of 4: is the maximum ℓ(n − 2) − 1 or ℓ(n − 2)?
- ℓ ≡ 2 or 3 (mod 4) and large n that is not a multiple of 4: Section 4 leaves three possible values each.
- Small n, above all odd n, where other constructions can be larger. If ℓ is even and n = ℓ − 1 is a power of an odd prime, projective planes give (ℓ − 1)² strings, as Füredi, Imolay and Schweitzer point out.
