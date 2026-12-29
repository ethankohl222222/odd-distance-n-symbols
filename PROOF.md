# Proof

Strings have length ℓ over the symbols 0, 1, …, n − 1. The distance d(x, y) is the number of places where x and y differ. An **odd collection** is a set of strings with all pairwise distances odd, and f(ℓ, n) is the largest size of one. Put

&nbsp;&nbsp;&nbsp;&nbsp;ε(ℓ) = 1, 2, −1, 0 for ℓ ≡ 0, 1, 2, 3 (mod 4).

> **Theorem.**
>
> - **(a)** f(ℓ, n) ≥ ℓ(n − 2) + ε(ℓ) for all n ≥ 4 and ℓ ≥ 1 with ℓ ≠ 2.
> - **(b)** f(ℓ, n) ≤ ℓ(n − 2) + 2 for every even n.
> - **(c)** If n is a multiple of 4, then f(ℓ, n) ≤ ℓ(n − 2) + 1 for ℓ ≡ 0 and f(ℓ, n) ≤ ℓ(n − 2) for ℓ ≡ 2, 3 (mod 4).
> - **(d)** If ℓ ≥ 3 and n > ℓ² · 4^(ℓ−1), then f(ℓ, n) ≤ ℓ(n − 2) + 2 for odd ℓ and f(ℓ, n) ≤ ℓ(n − 2) + 1 for even ℓ.

So f(ℓ, n) = ℓ(n − 2) + ε(ℓ) in these cases: ℓ ≡ 1 with n ≥ 4 even or n large, ℓ ≡ 0 with n a multiple of 4 or n large, and ℓ ≡ 3 with n a multiple of 4. Section 9 (Theorem 4) adds ℓ ≡ 0 with every even n, and ℓ ≡ 2 with n ≥ 8 a multiple of 4. So for n = 8, 12, 16, … the formula holds at every length except 2. For n = 6, 10, 14, … long strings follow a different formula, ℓ(n − 2) + 1 for even ℓ and ℓ(n − 2) + 2 for odd ℓ.

Parts (a), (b) and (c) are checked by Lean in [`lean/XorPower.lean`](lean/XorPower.lean). Part (d) is not.

Section 7 is about odd n. There, Theorem 2 gives the exact growth rate for every odd prime power n, and a better lower bound for the other odd n. It is checked by Lean in [`lean/Odd.lean`](lean/Odd.lean), except for prime powers that are not primes.

Section 8 settles length 4 for every odd n (Theorem 3: f(4, n) = 4n − 7). Lean checks it for every odd n ≥ 5 in [`lean/Length4.lean`](lean/Length4.lean).

Section 9 settles the remaining cases for even n as far as described above (Theorem 4). Lean checks it in [`lean/Even.lean`](lean/Even.lean), except the planes over 9 and 25 elements, which [`verify.py`](verify.py) checks.

Section 10 (Theorem 5) describes the collections that reach the bound of Theorem 4 (i). Lean does not check it; [`verify.py`](verify.py) tests it on examples.

Section 11 (Theorem 6) uses it, together with a computer search, to show f(6, 10) ≤ 48.

| On this page | In the Lean file |
|---|---|
| (a) | `lower`, `lower_two` |
| (b) | `upper_even` |
| (c) | `upper` |
| exact values for multiples of 4 | `main`, `remainder_two` |
| exact values for ℓ ≡ 1 and even n | `remainder_one` |
| n = 4, every ℓ | `four_symbols` |
| (e) | `upper_all` (in `Odd.lean`) |
| (f) for primes q | `simplex_largest` |
| (g) | `stack` |
| (h) for primes Q | `odd_gain`, and `table_15`, …, `table_99` for the rows of the table in Section 7.4 |
| Theorem 3 (odd n ≥ 5) | `length_four` (in `Length4.lean`) |
| Lemma A | `lemmaA` |
| Lemma 4 for ℓ = 4, lines in all four directions | `four_lines` |
| Section 8.3, a direction without lines | `free_dir` (some line exists), `no_lines` (no line at all) |
| Theorem 4 (i) | `upper_even_length`, and `length_zero_mod_four` for ℓ ≡ 0 (in `Even.lean`) |
| Theorem 4 (ii) | `upper_four_two`, `multiple_of_four_two`, and `multiple_of_four` for every length |
| Theorem 4 (iii) for primes q | `seed`, `glue`, `two_mod_four`; `six_symbols` for n = 6 |
| Lemmas 5 and 6 | `some_even_place`, `two_families` |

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

Collections of the same sizes for ℓ = 3, 4, 6, 7 and 8, built differently, appear in L. Eriksson's repository [kneser-xor-power-cliques](https://github.com/lluiseriksson/kneser-xor-power-cliques) (December 2026). For ℓ = 5 it gives 5n − 10.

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

## 7. Odd numbers of symbols

Alon and Lubetzky proved that the growth rate x(n) = lim f(ℓ, n)/ℓ (ℓ → ∞) exists, and asked for its exact value for n ≥ 3 (Question 4.3 in [their paper](https://www.cs.tau.ac.il/~nogaa/PDFS/xor4.pdf)). Parts (a) and (b) give x(n) = n − 2 for every even n. This section is about odd n.

> **Theorem 2.**
>
> - **(e)** f(ℓ, n) ≤ ℓ(n − 1) + 1 for all n ≥ 1 and ℓ ≥ 0.
> - **(f)** If q is an odd prime power and k ≥ 1, then f((q^k − 1)/(q − 1), q) = q^k. Hence x(q) = q − 1.
> - **(g)** If Q ≤ f(c, n), then f(cL, n) ≥ f(L, Q) for every L. Hence x(n) ≥ x(Q)/c.
> - **(h)** Let n ≥ 3 be odd. If c ≡ 1 (mod 4) and Q = c(n − 2) + 2 is a prime power, then x(n) ≥ n − 2 + 1/c. Such a c always exists, so x(n) > n − 2 for every odd n.

Together with x(n) = n − 2 for even n, this answers the question of Alon and Lubetzky for every n except the odd n that are not prime powers (15, 21, 33, 35, 39, 45, …). For those, n − 2 < x(n) ≤ n − 1.

Part (e) is due to Füredi, Imolay and Schweitzer (Theorem 9 in the journal version, Theorem 3.1 on arXiv). A short proof is included below because Lean checks it in this form. For q = 3, part (f) also follows from the exact values of f(ℓ, 3) mentioned in the README.

### 7.1 The upper bound (e)

Let b, x₁, …, x_K be an odd collection, with vectors vᵢ = xᵢ + b as in Section 2, and let b̂ be the vector of b itself: a single 1 in each block, at the position of its symbol. Counting place by place, vᵢ·b̂ ≡ d(xᵢ, b) ≡ 1. Recall that vᵢ·vⱼ = 1 for i ≠ j and vᵢ·vᵢ = 0.

For T ⊂ {1, …, K}, the product of Σ_{i∈T} vᵢ with b̂ is |T| modulo 2, and its product with vᵢ is |T| if i ∉ T and |T| − 1 if i ∈ T. So the products determine T, and the 2^K sums are all different. They all have even blocks, and there are 2^(ℓ(n−1)) such vectors. Hence K ≤ ℓ(n − 1), and the collection has at most ℓ(n − 1) + 1 strings. ∎

Unlike Lemma 1, this needs neither n nor K to be even. Eriksson's repository mentioned in Section 1 contains a different Lean proof of (e).

### 7.2 Simplex codes (f)

Let F be the field with q elements, q odd. Pick one non-zero vector on each line through the origin of F^k. These are ℓ = (q^k − 1)/(q − 1) vectors g₁, …, g_ℓ. For every m ∈ F^k take the string (m·g₁, …, m·g_ℓ), which gives q^k strings.

Two strings from m ≠ m′ agree at place j exactly when (m − m′)·gⱼ = 0, that is, when gⱼ lies in a fixed hyperplane. That hyperplane contains (q^(k−1) − 1)/(q − 1) of the lines, so the two strings differ in ℓ − (q^(k−1) − 1)/(q − 1) = q^(k−1) places. This number is odd.

So f(ℓ, q) ≥ q^k = ℓ(q − 1) + 1, which equals the bound (e). Letting k grow gives x(q) ≥ q − 1, and (e) gives x(q) ≤ q − 1. ∎

These strings form the q-ary simplex code of dimension k, a classical code in which all distances are equal. For k = 2 they are the projective-plane examples: Alon and Lubetzky used affine planes to show x(q) ≥ q − 1 − q/(q + 2), and Füredi, Imolay and Schweitzer noted that projective planes reach (e). Eriksson's repository notes the case q = 3, k = 2. In Lean, the code is built over the integers modulo a prime p by induction on k, and two code words are shown to differ in exactly p^(k−1) places.

### 7.3 Stacking (g)

Let w₁, …, w_Q be an odd collection of length c over n symbols, and S an odd collection of length L over Q symbols. In every string of S, replace each symbol a by the string w_a. Take two strings of S. Where they agree, the replacements are equal. Where they differ, the replacements differ in an odd number of places, and there is an odd number of such positions. A sum of an odd number of odd numbers is odd, so the new strings form an odd collection of length cL with |S| strings. ∎

The growth rate bound follows because f(L, Q)/(cL) tends to x(Q)/c.

### 7.4 Odd n that are not prime powers (h)

By (a), f(c, n) ≥ c(n − 2) + 2 if c ≡ 1 (mod 4). If Q = c(n − 2) + 2 is a prime power, then (f) and (g) give x(n) ≥ x(Q)/c = (Q − 1)/c = n − 2 + 1/c.

Write c = 4j + 1. Then Q = 4(n − 2)j + n, and gcd(4(n − 2), n) = 1 because n is odd. By Dirichlet's theorem this progression contains a prime. ∎

The smallest such c gives these bounds (every Q here is prime):

| n | c | Q | x(n) is at least | x(n) is at most |
|---|---|---|---|---|
| 15 | 5 | 67 | 13.2 | 14 |
| 21 | 5 | 97 | 19.2 | 20 |
| 33 | 5 | 157 | 31.2 | 32 |
| 35 | 5 | 167 | 33.2 | 34 |
| 39 | 17 | 631 | 37 + 1/17 | 38 |
| 45 | 9 | 389 | 43 + 1/9 | 44 |
| 51 | 9 | 443 | 49 + 1/9 | 50 |
| 55 | 9 | 479 | 53 + 1/9 | 54 |
| 57 | 5 | 277 | 55.2 | 56 |
| 63 | 5 | 307 | 61.2 | 62 |
| 65 | 5 | 317 | 63.2 | 64 |
| 69 | 5 | 337 | 67.2 | 68 |
| 75 | 5 | 367 | 73.2 | 74 |
| 77 | 9 | 677 | 75 + 1/9 | 76 |
| 85 | 33 | 2741 | 83 + 1/33 | 84 |
| 87 | 17 | 1447 | 85 + 1/17 | 86 |
| 91 | 21 | 1871 | 89 + 1/21 | 90 |
| 93 | 5 | 457 | 91.2 | 92 |
| 95 | 5 | 467 | 93.2 | 94 |
| 99 | 5 | 487 | 97.2 | 98 |

Before this, the best lower bound for these n was n − 2, from (a) or from Füredi, Imolay and Schweitzer.

The construction also gives concrete collections. For n = 15, the 67 strings of length 5 from (a), put into the simplex code over 67 symbols with k = 2, give 4489 strings of length 340. Part (a) gives 4421 at this length and the upper bound is 4761. [`verify.py`](verify.py) checks all 10,073,316 pairs.

---

## 8. Length 4 for odd n

> **Theorem 3.** For every odd n ≥ 5, f(4, n) = 4n − 7.

Part (a) gives 4n − 7 strings, so we need to show that there are no more. Together with part (c) for multiples of 4 and a complete search for n = 6 (f(4, 6) = 17), this settles length 4 for every n ≥ 4 except n ≡ 2 (mod 4) with n ≥ 10. Those are settled by Theorem 4 (i) in Section 9: f(4, n) = 4n − 7 for every n ≥ 5.

The proof combines a lemma about distance 1 (Section 8.2), which holds for every length, with counting for length 4 (Section 8.3). Lean checks the whole proof (`length_four`).

### 8.1 Lines

Let S be an odd collection of length ℓ. A *line* is a pair of strings at distance 1. Its *direction* is the place where they differ. Being at distance at most 1 is an equivalence relation on S, because d(x, y) = d(y, z) = 1 forces d(x, z) ≤ 2, and 2 is even. Call its classes *blocks*. The strings of a block with two or more strings all differ at the same place, since d(x, y) = d(y, z) = 1 at different places would give d(x, z) = 2. That place is the *direction* of the block. Its strings agree everywhere else, and A(B) denotes their symbols at that place.

**Lemma A.** Let B be a block with two or more strings and direction i, and let x ∈ S be outside B. Then x_i ∉ A(B).

*Proof.* For y ∈ B, the number of places where x and y agree is [x_i = y_i] plus the number of places j ≠ i where x agrees with the common symbol of B. The second term is the same for all y ∈ B, and the total has the same parity, ℓ − 1, for all y. Since y_i takes at least two values, [x_i = y_i] cannot change with y, so it is 0. ∎

### 8.2 Lines in many directions

**Lemma 4.** Let n be odd. If S has lines in k different directions, then |S| ≤ ℓ(n − 1) + 1 − k if k is even, and |S| ≤ ℓ(n − 1) + 2 − k if k is odd.

*Proof.* If ℓ is even, add a place where every string has the same symbol, from an alphabet with one symbol. This changes no distance, and the counting below goes through with blocks of size n and one block of size 1. So the number of blocks is odd. As in Section 4, the strings are orthonormal vectors. They lie in the space U of vectors whose blocks all have the same parity, and dim U = ℓ(n − 1) + 1. U is nondegenerate: its orthogonal complement consists of the sums Σ_{j∈J} 1ⱼ with |J| even, and since all blocks have odd size, such a sum is in U only if J is empty. So the vectors in U orthogonal to all strings form a space D of dimension ℓ(n − 1) + 1 − |S|, and it suffices to find k − [k odd] independent vectors in D.

Let B be a block with two or more strings, direction i and common symbols b_j (j ≠ i). Put

&nbsp;&nbsp;&nbsp;&nbsp;d_B = Σ_{j≠i} (1ⱼ + e(j, b_j)),

summed over the original places j ≠ i. (In the string obtained from a string of B by writing a new symbol at place i, these are the old symbols, plus all-ones blocks.)

- *d_B ∈ U*: block i is 0, and every other block has n − 1 ones, an even number.
- *d_B is orthogonal to every x ∈ S*: d_B · x̂ = (ℓ − 1) + (number of places j ≠ i with x_j = b_j). For x ∈ B this is 2(ℓ − 1). For x ∉ B, Lemma A says x agrees with any y ∈ B exactly at those places j ≠ i, so their number has the parity of ℓ − 1. Either way the product is 0.
- *Different directions*: if B′ has direction i′ ≠ i and common symbols b′, then d_B · d_B′ = Σ_{j∉{i,i′}} (n + 2 + [b_j = b′_j]). By Lemma A, the number of places j ∉ {i, i′} with b_j = b′_j is the number of places where a string of B and a string of B′ agree, which has the parity of ℓ − 1. So d_B · d_B′ = (ℓ − 2) + (ℓ − 1) = 1 modulo 2.
- *Norm*: d_B · d_B = (ℓ − 1)(n + 3) = 0 modulo 2.

Take one such block for each of the k directions. Their vectors d_B have the k × k Gram matrix with 0 on the diagonal and 1 elsewhere. Modulo 2 this matrix squares to the identity when k is even, and has the all-ones vector in its kernel and rank k − 1 when k is odd. ∎

Lean checks the case ℓ = 4, k = 4 (`four_lines`) in the form of Section 7.1. Relative to a string b of S, take the vectors vᵢ of the other strings and the four vectors d_B. Each d_B has even blocks, product 0 with every vᵢ and with b̂, and product 1 with the other three. So the products with b̂, the vᵢ and the d_B still show which vectors a sum contains, all 2^(K+4) sums are different, and K + 4 ≤ 4(n − 1).

So a collection with lines in all ℓ directions has at most ℓ(n − 2) + 2 strings for odd ℓ and ℓ(n − 2) + 1 for even ℓ. For ℓ ≡ 0, 1 (mod 4) this is the size of the collections in part (a), which do have lines in every direction. A collection that beats part (a) at these lengths must avoid lines in some direction.

### 8.3 Proof of Theorem 3

Let ℓ = 4 and n ≥ 5 odd. If S has lines in all four directions, Lemma 4 gives |S| ≤ 4(n − 1) + 1 − 4 = 4n − 7. So suppose no line has direction p₀.

Strings from different blocks are at distance 3, so they agree in exactly one place. For each place p, let s_p be the number of strings in blocks of direction p, so s_{p₀} = 0, and let o_p be the number of different symbols that all other strings have at place p. Let τ be the number of strings that form a block on their own (*single strings*). Then |S| = Σ_p s_p + τ.

Fix a place p. The strings of a block of direction p have different symbols at place p, and by Lemma A no string outside the block has one of them there. So s_p + o_p ≤ n, and

&nbsp;&nbsp;&nbsp;&nbsp;|S| ≤ Σ_{p≠p₀} (n − o_p) + τ = 3n − Σ_{p≠p₀} o_p + τ.

*Some line exists.* Let y, z ∈ S differ in place p only, and let q, r be the two places other than p₀ and p. Every single string agrees with y in exactly one place, and by Lemma A not in place p. Let t₀, t_q and t_r be the numbers of single strings that agree with y in place p₀, q and r, so τ = t₀ + t_q + t_r. Single strings that agree with y in the same place agree with each other only there.

- Those agreeing with y in place p₀ have t₀ different symbols at place p, so o_p ≥ t₀.
- Those agreeing with y in place r have t_r different symbols at place q, all different from y's. Since y is not on a line in direction q, o_q ≥ t_r + 1.
- In the same way o_r ≥ t_q + 1.

So Σ_{p≠p₀} o_p ≥ τ + 2, and |S| ≤ 3n − 2 ≤ 4n − 7.

*No line at all.* Then all strings are single. Suppose four of them have the same symbol at place q, and z has a different symbol there. The four agree pairwise only at q, so z agrees with at most one of them at each of the other three places. But z has to agree with each of the four once. So there are two cases.

- All strings have the same symbol at some place q. Then they have different symbols at any other place, so |S| ≤ n.
- No symbol at any place is shared by four strings. Fix x ∈ S. Every other string agrees with x in exactly one place, and at most two do so in each place, so |S| ≤ 1 + 4 · 2 = 9.

Both are at most 4n − 7 for n ≥ 5. ∎

The first version of this section gave only |S| ≤ 3n when some direction has no lines. That covers n ≥ 7, and n = 5 rested on computer searches. Lean checks the count above for every odd n ≥ 5, and the searches agree: f(4, 5) = 13 ([`verify.py`](verify.py), [`search/mc.c`](search/mc.c)).

Lemma 4 is the only step that uses that n is odd. For even n the same value follows from Theorem 4 (i) in Section 9.

---

## 9. Even n: the remaining cases

> **Theorem 4.** Let n ≥ 4 be even.
>
> - **(i)** For even ℓ, f(ℓ, n) ≤ ℓ(n − 2) + 1. Hence f(ℓ, n) = ℓ(n − 2) + 1 for every ℓ ≡ 0 (mod 4).
> - **(ii)** If n ≥ 8 is a multiple of 4 and ℓ ≡ 2 (mod 4), then f(ℓ, n) ≤ ℓ(n − 2) − 1. Hence f(ℓ, n) = ℓ(n − 2) − 1 for ℓ ≥ 6.
> - **(iii)** Let n ≡ 2 (mod 4), c ≡ 1 (mod 4), and let q = c(n − 2) + 1 be a prime power. Then for every ℓ ≥ L = c(q + 1), f(ℓ, n) = ℓ(n − 2) + 1 if ℓ is even and ℓ(n − 2) + 2 if ℓ is odd.

So for n = 8, 12, 16, … the formula ℓ(n − 2) + ε(ℓ) holds at every length except 2. For n = 6, 10, 14, … the formula is different: ℓ(n − 2) + 1 for even ℓ and ℓ(n − 2) + 2 for odd ℓ. This holds for ℓ ≡ 0, 1 (mod 4) at every length, and for ℓ ≡ 2, 3 (mod 4) from L on. By Dirichlet's theorem there is a prime q ≡ n − 1 (mod 4(n − 2)), so some L exists for every n. The smallest L:

| n | 6 | 10 | 14 | 18 | 22 | 26 | 30 | 34 | 38 | 42 | 46 | 50 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| q | 5 | 9 | 13 | 17 | 101 | 25 | 29 | 289 | 37 | 41 | 397 | 49 |
| L | 6 | 10 | 14 | 18 | 510 | 26 | 30 | 2610 | 38 | 42 | 3582 | 50 |

For n = 6 every length is settled: f(ℓ, 6) = 4ℓ + 1 for even ℓ ≥ 4, 4ℓ + 2 for odd ℓ ≥ 5, and f(3, 6) = 12 by Section 5.

Lean checks (i), (ii) and the n = 6 case, and (iii) when q is a prime (`upper_even_length`, `upper_four_two`, `two_mod_four`, `six_symbols` in [`lean/Even.lean`](lean/Even.lean)). For the prime powers q = 9 and 25 (n = 10 and 26), [`verify.py`](verify.py) checks the planes by computer.

### 9.1 Two counting facts

Write μ_p(a) for the number of strings with the symbol a at place p.

**Lemma 5.** Let ℓ be even and let the collection b, x₁, …, x_K have an even number of strings (so K is odd). Then at some place p, the symbol b_p occurs an even number of times.

*Proof.* Σ_p μ_p(b_p) counts the pairs (x, p) with x_p = b_p, so it equals Σ_x (ℓ − d(x, b)). The term for b is ℓ, which is even. The other K terms are odd, because ℓ is even and the distances are odd. So the sum is odd. If all ℓ numbers μ_p(b_p) were odd, their sum would be even. ∎

**Lemma 6.** Lemma 1 holds for two families at once: let u₁, …, u_s and w₁, …, w_r have even blocks, with product 1 between any two of the u's and between any two of the w's, and product 0 between a u and a w. If s and r are even, then the 2^(s+r+ℓ) sums Σ_{T} uᵢ + Σ_{T'} wⱼ + Σ_{A} 1ⱼ are all different, so s + r ≤ ℓ(n − 2).

*Proof.* The products with the u's determine T as in Lemma 1, because the w's and the 1ⱼ contribute 0. In the same way the products with the w's determine T', and then A is determined. ∎

### 9.2 Proof of (i) and (ii)

Use the notation of Section 2: b, x₁, …, x_K is an odd collection and vᵢ = xᵢ + b. Fix a place p. For a symbol c ≠ b_p let e_c be the vector with 1s at b_p and c in block p and nothing else (it is the vector of b with c written at place p, plus b). Its product with vᵢ is 1 exactly when xᵢ has neither b_p nor c at place p; say that xᵢ *avoids* b_p and c, and let N_c be the number of such i. Counting the xᵢ by their symbol at place p,

&nbsp;&nbsp;&nbsp;&nbsp;N_c + (μ_p(b_p) − 1) + μ_p(c) = K.

We consider two cases: **(A)** K = ℓ(n − 2) + 1, and **(B)** n ≡ 0 (mod 4), ℓ ≡ 2 (mod 4) and K = ℓ(n − 2) − 1. In both, K is odd.

**Step 1: every N_c is even.** Suppose N_c is odd, and let t = e_c + Σ vᵢ over the i that avoid. Then t·vⱼ = N_c ≡ 1 for every j, and t has even blocks. In case (A), t and v₁, …, v_K are ℓ(n − 2) + 2 vectors with even blocks and pairwise product 1. Lemma 1 uses nothing else about its vectors, so it applies and gives at most ℓ(n − 2) of them. In case (B), Q(t) = 1 + N_c(N_c + 1)/2 + N_c, which is 1 if N_c ≡ 1 (mod 4). If N_c ≡ 3 (mod 4), take the sum over the i that do *not* avoid instead: there are K − N_c ≡ 0 (mod 4) of them, the products with all vⱼ are again 1, and Q = 1. Either way, t and v₁, …, v_K are ℓ(n − 2) vectors with Q = 1 and pairwise product 1, which the sign count of Section 3 does not allow for ℓ ≡ 2 (mod 4).

**Step 2: b_p occurs an odd number of times.** Suppose μ_p(b_p) is even. By Step 1 and the count above, μ_p(c) is even for every c ≠ b_p. For c ≠ b_p let t_c = e_c + Σ vᵢ over the i that avoid b_p and c. Now t_c·vⱼ = N_c ≡ 0 for all j. For c ≠ c', the product t_c·t_{c'} = t_c·e_{c'} is e_c·e_{c'} = 1 plus the number of xᵢ that avoid b_p, c and c', which is N_{c'} − μ_p(c), an even number. So the t_c have pairwise product 1 and are orthogonal to all vᵢ. Take K − 1 of the vᵢ (an even number) and m of the t_c, with m = 2 in case (A) and m = 4 in case (B); this needs n − 1 ≥ m, so n ≥ 4 and n ≥ 8 respectively. Lemma 6 gives K − 1 + m ≤ ℓ(n − 2), that is ℓ(n − 2) + 2 ≤ ℓ(n − 2). This is impossible.

**Conclusion.** For even ℓ, Step 2 says that b_p occurs an odd number of times at every place, and Lemma 5 says it does not. So neither case can happen. If ℓ is even and n ≥ 4 is even, there are at most ℓ(n − 2) + 1 strings, because ℓ(n − 2) + 2 strings would be case (A). If moreover n ≥ 8 is a multiple of 4 and ℓ ≡ 2 (mod 4), Section 3 already gives at most ℓ(n − 2), and exactly ℓ(n − 2) would be case (B). This proves (i) and (ii). ∎

For n = 4 there are only three symbols other than b_p, Step 2 fails in case (B), and indeed f(6, 4) = 12 = 6 · 2.

### 9.3 Proof of (iii): planes with a spare symbol

Call a string p a *partner* of an odd collection T if d(p, t) is even for every t ∈ T. The string 1111 is a partner of the gadget of Section 1.

**Gluing.** Let S be an odd collection containing s₀, and let T be an odd collection with a partner p. Then the strings s p for s ∈ S other than s₀, together with the strings s₀ t for t ∈ T, form an odd collection of length ℓ_S + ℓ_T with |S| − 1 + |T| strings. Indeed d(s p, s' p) = d(s, s'), d(s₀ t, s₀ t') = d(t, t'), and d(s p, s₀ t) = d(s, s₀) + d(p, t) is odd plus even.

**The seed.** Let q = c(n − 2) + 1 be an odd prime power with c ≡ 1 (mod 4). Part (a) gives c(n − 2) + 2 = q + 1 strings of length c over n symbols. The plane code over the field with q elements (the simplex code of Section 7.2 with k = 2) has q² strings of length q + 1, any two at distance q. Write it over q + 1 symbols, one of which is never used, and stack (Section 7.3): replace each symbol by its string of length c. The result T has q² strings of length L = c(q + 1). The spare symbol written at every place, stacked in the same way, is a partner of T: by the stacking argument its distance to a string of T has the parity of q + 1, which is even. Since c(n − 2) = q − 1,

&nbsp;&nbsp;&nbsp;&nbsp;L(n − 2) + 1 = (q + 1)(q − 1) + 1 = q².

Also L ≡ 2 (mod 4), because c ≡ 1 and q + 1 = c(n − 2) + 2 ≡ 2 (mod 4). For n = 6 and c = 1 this is the plane of order 5 with a sixth symbol that is never used: 25 strings of length 6.

**All longer lengths.** T itself has L(n − 2) + 1 strings. Gluing T to the n strings of length 1 gives (L + 1)(n − 2) + 2 strings of length L + 1. Adding gadgets as in Section 1 adds 4(n − 2) strings for every 4 places. This gives ℓ(n − 2) + 1 strings for every ℓ ≡ 2 (mod 4) with ℓ ≥ L and ℓ(n − 2) + 2 for every ℓ ≡ 3 (mod 4) with ℓ > L. The upper bounds are (i) and (b), and for ℓ ≡ 0, 1 (mod 4) the values are (i) and Section 1. This proves (iii). ∎

---

## 10. The shape of a largest collection

This section is about collections that reach the bound of Theorem 4 (i). It does not settle a new value, but it says what a collection of 49 strings of length 6 over 10 symbols would have to look like, and it explains why the planes with a spare symbol in Section 9.3 cannot be shorter than n.

> **Theorem 5.** Let n ≥ 4 and ℓ ≥ 2 be even, and let S be an odd collection with ℓ(n − 2) + 1 strings.
>
> - **(a)** At every place p exactly one symbol z_p occurs an even number of times, and z = z₁ … z_ℓ is a partner of S.
> - **(b)** For places u ≠ v and symbols a ≠ z_u, b ≠ z_v, the number of strings with x_u ∈ {z_u, a} and x_v ∈ {z_v, b} is odd.
> - **(c)** At every place p, the n − 1 symbols other than z_p occur equally often modulo 4.
> - **(d)** No direction contains two lines. (A line is a block of Section 8.1 with two or more strings.)
> - **(e)** If some symbol z_u never occurs at its place u, then ℓ ≥ n.
> - **(f)** If ℓ ≡ 2 (mod 4), some direction contains no line.

The seeds of Section 9.3 with c = 1 never use the spare symbol, which is their partner, so by (e) no collection that leaves a partner symbol unused can be shorter than n. The gadget collections of Section 1 have a line in every direction, and by (f) that is possible only for ℓ ≡ 0 (mod 4).

**Corollary.** If f(ℓ, n) = ℓ(n − 2) + 1 for an even ℓ, then f(ℓ + 1, n) = (ℓ + 1)(n − 2) + 2. Indeed, (a) gives a partner, and gluing (Section 9.3) to the n strings of length 1 adds n − 1 strings and one place. So for 10 symbols, f(6, 10) = 49 would give f(7, 10) = 58.

### 10.1 Proof of (a)

Take b ∈ S and the vectors v₁, …, v_K of Section 2, K = ℓ(n − 2), which is even. By Lemma 1, the vᵢ and the 1ⱼ form a basis of the vectors with even blocks: each such vector is Σ_{i∈T} vᵢ + Σ_{j∈A} 1ⱼ for exactly one T and A. By the proof of Lemma 1, T is the set of i with product 1 if that set has even size, and its complement otherwise.

Suppose two symbols a, a′ both occur an even number of times at place p. Since |S| is odd, some b ∈ S has neither at p; use it as the base. The vector e(p, a) + e(p, a′) has product 1 with vᵢ exactly when xᵢ has a or a′ at p. That is an even number of i, so T is this set. Then block p of Σ_T vᵢ has μ_p(a) ones at a, μ_p(a′) ones at a′, and |T| at b_p, all even, so it is 0. But block p of e(p, a) + e(p, a′) + Σ_A 1ⱼ is nonzero. This contradiction shows that at most one symbol per place has even frequency. Since |S| is odd and n is even, an odd number of symbols have odd frequency, so exactly one has even frequency.

Let u = Σ_{y∈S} y, the sum of all string vectors. Block p of u has ones exactly at the symbols of odd frequency, so u + Σ_p 1_p is the vector of z. For x ∈ S, x · y = ℓ − d(x, y) is odd for y ≠ x and x · x = ℓ is even, so u · x ≡ |S| − 1 = ℓ(n − 2) is even. Also (Σ_p 1_p) · x = ℓ is even. So z · x is even, that is, z and x agree at an even number of places, and d(z, x) is even. ∎

From now on rename the symbols at each place so that z = 00…0. Then every string has an even number of nonzero places, 0 occurs an even number of times at every place, and every other symbol an odd number of times. Write A_{u,a} for the set of strings with x_u ∈ {0, a}.

### 10.2 Proof of (b)

Take b ∈ S with b_u ∉ {0, a}. It exists because a third symbol occurs at place u. Let X = S ∖ A_{u,a} and Y = S ∖ A_{v,b}. Both |X| and |Y| are even (odd minus odd), and b ∈ X.

The vector g = e(u, 0) + e(u, a) has product 1 with vᵢ exactly when xᵢ ∈ A_{u,a}, an odd number of i. So g = Σ_T vᵢ + Σ_A 1ⱼ with T = X ∖ {b}, of odd size. The vector g′ = e(v, 0) + e(v, b) has product 1 with vᵢ exactly when xᵢ ∈ A_{v,b} if b_v ∉ {0, b}, and exactly when xᵢ ∉ A_{v,b} otherwise. In both cases T′ = Y ∖ {b}. Now g · g′ = 0, because they live in different blocks, and the 1ⱼ are orthogonal to all vectors with even blocks, so

&nbsp;&nbsp;&nbsp;&nbsp;0 = (Σ_T vᵢ) · (Σ_{T′} vᵢ) = |T| · |T′| − |T ∩ T′|.

Since |T| is odd, this says |T′| ≡ |T ∩ T′|, that is, |Y| ≡ |X ∩ Y|, which is even. And |X ∩ Y| = |S| − |A_{u,a}| − |A_{v,b}| + |A_{u,a} ∩ A_{v,b}| ≡ 1 + 1 + 1 + |A_{u,a} ∩ A_{v,b}|. So |A_{u,a} ∩ A_{v,b}| is odd. ∎

### 10.3 Classes, and proof of (c)

Fix a place u. For a symbol a ≠ 0 let C_a be the set of strings with a at u (the *class* of a), and for j ≠ u let φ_j(a) be the set of symbols that occur an odd number of times at place j among the strings of C_a.

**Lemma 7.** For symbols a, a′ ≠ 0 and every place j ≠ u, the sets φ_j(a) and φ_j(a′) are equal or complementary. They are complementary at an even number of places j.

*Proof.* Write N(a, c) for the number of strings with a at u and c at j. By (b), N(a, c) + N(a, 0) ≡ 1 + N(0, c) + N(0, 0) for every c ≠ 0, and the same holds for a′. So N(a, c) + N(a′, c) ≡ N(a, 0) + N(a′, 0) for every c ≠ 0, and trivially for c = 0. The parity of N(a, c) + N(a′, c) does not depend on c, which is the first claim.

For the second, delete place u. Each x ∈ S becomes a vector r_x with ℓ − 1 blocks, and z becomes o. Since ℓ − 1 is odd, r_x · r_x = 1, and for x ≠ y, r_x · r_y = (ℓ − 1) − d(x, y) + [x_u ≠ y_u], which is 1 if x and y are in different classes (counting the strings with 0 at u as one class) and 0 otherwise. Also o · o = 1 and o · r_x = 1 exactly when x_u = 0. On the strings, the Gram matrix is I + J + (one all-ones block per class), so a vector w in its kernel satisfies w = (Σw) · 1 + Σ_classes (w · χ_C) χ_C and is constant on classes. Using that the class of 0 has even size and the others odd size, the kernel of the (|S| + 1) × (|S| + 1) Gram matrix consists of the vectors that are 0 on o and on the class of 0, constant on the other classes, and 1 on an even number of them. So it has dimension n − 2, and the rank is |S| + 1 − (n − 2) = (ℓ − 1)(n − 2) + 2.

All these vectors lie in the space U of vectors whose blocks all have the same parity. It has dimension (ℓ − 1)(n − 1) + 1, and the vectors of U orthogonal to all of U are the sums of an even number of the 1ⱼ (n is even), a space R of dimension ℓ − 2. Since the rank found above equals dim U − dim R, the span V of our vectors satisfies V + R = U. So a vector of V orthogonal to all of V is orthogonal to all of U, and lies in R.

The vector f = Σ_{x ∈ C_a ∪ C_{a′}} r_x is such a vector: |C_a| and |C_{a′}| are odd, so f · r_y = 1 + 1 for y in C_a or C_{a′} and 1 + 1 for all other y, and f · o = 0. So f is a sum of an even number of the 1ⱼ. Its block j is the symmetric difference of φ_j(a) and φ_j(a′), so they are complementary at an even number of places. ∎

*Proof of (c).* For a, a′ ≠ 0 write g = e(u, a) + e(u, a′) in the basis of Section 10.1, with a base b that has neither a nor a′ at u. As there, T is the set of strings in C_a ∪ C_{a′}, of even size μ_u(a) + μ_u(a′). Comparing blocks, A is the set of places where φ_j(a) and φ_j(a′) are complementary, of even size by Lemma 7. With Q(v) = |v|/2 modulo 2 as in Section 3, Q(vᵢ) = 1, Q(1ⱼ) = n/2 and Q(g) = 1, so

&nbsp;&nbsp;&nbsp;&nbsp;1 = Q(g) = |T| + |T|(|T| − 1)/2 + |A| · n/2 ≡ |T|(|T| + 1)/2 (mod 2).

As |T| is even, |T| ≡ 2 (mod 4), so μ_u(a) ≡ μ_u(a′) (mod 4). ∎

### 10.4 Proofs of (d), (e) and (f)

*(d).* Let B and B′ be lines in direction p, and y ∈ B, y′ ∈ B′. By Lemma A no other string has y_p or y′_p at place p, so their classes are {y} and {y′}. By Lemma 7 the sets {y_j} and {y′_j} are equal or complementary at each place j ≠ p, and with n ≥ 4 they must be equal. So y and y′ differ only at p, and B = B′. ∎

*(e).* Suppose no string has 0 at place u. For a ≠ 0, a place v ≠ u and every c ≠ 0, (b) says that N(a, c) + N(a, 0) is odd (with N counting strings with a at u and c or 0 at v). If N(a, 0) is even, every nonzero symbol occurs at v in C_a, so |C_a| ≥ n − 1. Every string of C_a has an even number of zeros, all outside u, so the sum of N(a, 0) over the ℓ − 1 places v ≠ u is even. As ℓ − 1 is odd, some N(a, 0) is even. So each of the n − 1 classes has at least n − 1 strings, and ℓ(n − 2) + 1 ≥ (n − 1)² = n(n − 2) + 1. ∎

*(f).* Suppose every direction contains a line. By (d) there is exactly one, B_p, using the symbols Λ_p at place p and the common symbols b^p_j at the other places j. Two strings of B_p differ only at p and both have an even number of nonzero places, so Λ_p does not contain 0, and an odd number of the b^p_j (j ≠ p) are nonzero.

Fix j and a symbol c ≠ 0. Use Lemma 7 at place j, comparing the class C_c with the class {y} of a string y of B_j, whose sets are {b^j_q}. The class C_c contains all of B_q exactly when b^q_j = c, and then its set at q contains Λ_q, so it is the complement of {b^j_q}. Otherwise no string of C_c has a symbol of Λ_q at q, and its set at q is {b^j_q}. So the number n_j(c) of lines B_q (q ≠ j) whose strings have c at j is even.

Now pick y_p ∈ B_p for every p. For strings with an even number of nonzero places, d(x, y) has the parity of the number of places where both are nonzero and different. For y_p and y_q (p ≠ q) such places are: p, if b^q_p ≠ 0; q, if b^p_q ≠ 0; and the places j ∉ {p, q} with b^p_j, b^q_j nonzero and different. Add up over all pairs. The first two kinds give Σ_p #{q : b^p_q ≠ 0}, a sum of ℓ odd numbers, so ≡ ℓ. At a place j, the third kind counts the pairs of lines with nonzero, different symbols at j, which is C(m, 2) − Σ_c C(n_j(c), 2) with m = Σ_c n_j(c). For even numbers C(m, 2) ≡ m/2, so this is ≡ m/2 − Σ_c n_j(c)/2 = 0. All distances are odd, so

&nbsp;&nbsp;&nbsp;&nbsp;ℓ(ℓ − 1)/2 ≡ ℓ (mod 2),

that is, ℓ ≡ 0 or 3 (mod 4). ∎

### 10.5 Consequences for the open lengths

Let n ≡ 2 (mod 4) and ℓ ≡ 2 (mod 4) with ℓ < n, for example ℓ = 6 and n = 10. A collection with ℓ(n − 2) + 1 strings would have a direction without lines (f), and every place would use its partner symbol (e). There is at most one line in every direction (d), and the frequencies obey (c).

Line-free directions that use the partner symbol do occur: a SAT solver found a collection of 25 strings of length 6 over 6 symbols with lines in one direction only, and four line-free directions that all use the partner symbol (in [`verify.py`](verify.py)). So Theorem 5 alone does not decide f(6, 10). Section 11 combines it with a computer search and shows that 49 strings are impossible.

[`verify.py`](verify.py) checks (a)–(f) and Lemma 7 on all collections of this repository that reach ℓ(n − 2) + 1, and on the two collections of 25 strings found by the solver. Lean does not check Theorem 5.

---

## 11. Length 6 over 10 symbols

> **Theorem 6.** f(6, 10) ≤ 48. So f(6, 10) is 47 or 48.

Part (a) gives 47 and Theorem 4 (i) gives at most 49, so we must rule out a collection S of 49 strings. Theorem 5 splits this into 14 cases and 194 sub-cases, and a SAT solver settles each. The search programs are in [`search/length6`](search/length6). Lean does not check this section.

### 11.1 Classes at a line-free place

Rename the symbols at each place so that the partner of Theorem 5 (a) is 000000. Then every string has an even number of nonzero places, and at every place 0 occurs an even number of times and every other symbol an odd number of times. By (f) some direction has no line. Move that place to the front and call it place 0. For a symbol a, the *class* C_a is the set of strings with a at place 0. Write m₀ = |C_0| and s_a = |C_a|.

On the other five places, two strings of the same class have odd distance, and two strings of different classes have even distance, which is not 0 because place 0 has no line. A string of C_a with a ≠ 0 has an even number of zeros among these five places, and a string of C_0 has an odd number.

**The counts at place 0.** m₀ is even and at least 2 by (e). The s_a with a ≠ 0 are odd and congruent modulo 4 by (c). At most one of them is 1: two classes {y} and {y′} would have, by Lemma 7, equal sets {y_j} = {y′_j} at every place j ≠ 0, so y and y′ would differ only at place 0.

**Types.** Fix one of the five other places, v. Let o be the parity of the number of strings in C_0 with 0 at v, and let σ be the set of nonzero symbols that occur in C_0 at v a number of times with the same parity as o. Put B = |σ|; it is odd, and o + (number of symbols with an odd count in C_0 at v) ≤ m₀. By (b), for a ≠ 0 and c ≠ 0 the numbers of strings of C_a with 0 at v and with c at v add up to 1 + (number in C_0 with 0) + (number in C_0 with c), modulo 2. So the symbols that occur an odd number of times at v among the strings of C_a are exactly those of σ if C_a has an even number of zeros at v, and exactly the 10 − B symbols outside σ (including 0) if it has an odd number. Call B the *type* of v. Each of these symbols needs a string of C_a, so s_a ≥ B or s_a ≥ 10 − B accordingly.

Three parity facts restrict the choices. Each class C_a with a ≠ 0 has an odd number of zeros at an even number of the five places, because its strings have an even number of zeros there. For the same reason applied to C_0, which has even size, o is 1 at an even number of places. A class of three strings has three different symbols at an odd number of places: its three distances are odd, and a place showing at most two different symbols separates an even number of its three pairs.

**The cases.** Minimizing over these choices (the values of o and B at the five places, and for each class the places where it has an odd number of zeros) gives s_a ≥ 7, 5, 3 for m₀ = 2, 4, 6, and nothing beyond s_a ≥ 1 for larger m₀. Together with s_1 + … + s_9 = 49 − m₀ this leaves 14 possibilities for (m₀; s_1, …, s_9), with s_1 ≥ … ≥ s_9:

(4; 5⁹), (6; 19, 3⁸), (6; 15, 7, 3⁷), (6; 11, 11, 3⁷), (6; 11, 7, 7, 3⁶), (6; 7⁴, 3⁵), (8; 5⁸, 1), (10; 15, 3⁸), (10; 11, 7, 3⁷), (10; 7³, 3⁶), (14; 11, 3⁸), (14; 7², 3⁷), (18; 7, 3⁸), (22; 3⁹).

For each case the same conditions allow only some multisets of types for the five places: 38 for (4; 5⁹), 11 for each case with m₀ = 6, 3 for (8; 5⁸, 1) and 14 for each of the other seven, 194 in all. Within one of these, order the five places by type and rename the nonzero symbols at each place v so that σ = {1, …, B_v}.

### 11.2 The search

For each of the 194 pairs (case, types), a SAT solver first looks for the classes C_1, …, C_9 alone, as strings on the five places other than 0, with these conditions: odd distances inside a class and even nonzero distances across classes, an even number of zeros in each string, and in each class at each place v odd counts exactly on {1, …, B_v} or exactly on its complement. This has no solution for 187 of the 194 pairs.

The other seven pairs are the types {1, 1, 1, 1, 3} in case (6; 19, 3⁸); {1, 1, 1, 1, 3}, {1, 1, 1, 7, 9} and {1, 7, 9, 9, 9} in case (10; 15, 3⁸); and {1, 1, 1, 1, 3}, {1, 1, 1, 7, 9} and {3, 9, 9, 9, 9} in case (22; 3⁹). For these, the full model adds C_0 and these facts at the five other places: the frequency parities of (a), the pair rule (b) for every pair of places, the mod 4 law (c), (e), the lower bounds on class sizes of Section 11.1 (which hold at every place, not only at place 0), and, from (d) and Lemma A, that each direction has lines in at most one class and then all its nonzero symbols occur 1 modulo 4 times. It has no solution either.

Both models break symmetry only by orderings that every solution can be brought into: the strings inside a class, classes of equal size, places of equal type, and the symbols inside {1, …, B_v} and outside it. All of these are lex-leader conditions for one fixed order, so they can be imposed together.

### 11.3 Checking

- **Two solvers.** CryptoMiniSat 5.20, which works with parity constraints directly, settled all 194 pairs, in 39 minutes in all and at most 9 minutes for one. CaDiCaL 3.1.1 settled them again from a translation into plain clauses (186 pairs with the class-only model, 8 with the full model) and wrote a DRAT proof of each answer, of up to 1.5 GB. drat-trim checked all 194 proofs. CaDiCaL took 39 minutes in all and drat-trim 17. The answers and times for every pair are in [`search/length6/results.json`](search/length6/results.json).
- **Six symbols, where the answer is known.** Run with n = 6 (and m₀ = 0 allowed, since there ℓ = n), the same programs leave three pairs, among them the patterns of the known collections of 25 strings (the plane, and the collection of Section 10.5), and the full model finds a valid collection for each of the three. The full model also accepts every known collection of 25 strings in normal form.
- **What has to be trusted.** Theorem 5 (whose proof is written out but not checked by Lean), the case split of Section 11.1, which [`verify.py`](verify.py) recomputes, and the translation of the conditions into the solver's input, in [`search/length6`](search/length6).

---

## 12. What is still open

- n ≡ 2 (mod 4) with n ≥ 10, at lengths ℓ ≡ 2 or 3 (mod 4) below the threshold L of Theorem 4 (iii). Three values are possible each: ℓ(n − 2) − 1 to ℓ(n − 2) + 1 for ℓ ≡ 2, and ℓ(n − 2) to ℓ(n − 2) + 2 for ℓ ≡ 3. The exception is f(6, 10), which is 47 or 48 by Section 11; f(7, 10) is still 56, 57 or 58. Is the threshold L of Theorem 4 (iii) the true one? For n = 22 it is 510, because 21 is not a prime power. Section 10 describes the shape a collection reaching ℓ(n − 2) + 1 at such a length would need, and shows that reaching it at an even length ℓ gives the top value at ℓ + 1 as well.
- ℓ ≡ 2 or 3 (mod 4) and large odd n: Section 4 leaves three possible values each.
- Odd n that are not prime powers: is x(n) = n − 1? By Section 7.3 it would be enough to find, for longer and longer lengths c, collections of c(n − 1) − o(c) strings. Stacking alone cannot do this, because it keeps the ratio of the inner collection.
- When is the bound (e) reached? Let n be odd and suppose some collection has ℓ(n − 1) + 1 strings. Then for any two places i ≠ j and any symbols a, b, the number of strings with a at place i and b at place j is odd. In particular there are at least n² strings, so ℓ ≥ n + 1. For ℓ = n + 1 every such number is exactly 1, which makes the collection a projective plane of order n. So f(16, 15) = 225 holds exactly when a projective plane of order 15 exists, which nobody knows.

  *Proof.* Let ℓ be odd. (For even ℓ, first add a place where every string has the same symbol. This changes no distance and keeps the count.) Let M be the matrix whose rows are the vectors of the strings. Then MMᵀ = I modulo 2, so P = MᵀM is the orthogonal projection onto the row space W. W lies in the space U of vectors whose blocks all have the same parity, and dim U = ℓ(n − 1) + 1 = dim W, so W = U. Its orthogonal complement is spanned by the vectors 1ᵢ + 1ⱼ. The vector e(j, b) splits as (e(j, b) + Σ_{i≠j} 1ᵢ) + Σ_{i≠j} 1ᵢ. The first part is in U because n is odd, and the second is orthogonal to U because ℓ − 1 is even. So P e(j, b) = e(j, b) + Σ_{i≠j} 1ᵢ. Its entry at (i, a) with i ≠ j is 1, and that entry is the number of strings with a at place i and b at place j, modulo 2. ∎

- Exact values for odd n away from the simplex lengths. Sections 1–4 do not settle them, and for small lengths other constructions can be larger: f(8, 7) = 49 from a projective plane, while (a) gives 41.
- Length 5 for odd n. Complete searches give f(5, 5) = 17 = 5 · 5 − 8 (the program [`search/mc.c`](search/mc.c)), and Lemma 4 shows that a collection with more than 5n − 8 strings has lines in at most three directions. But collections without any line can be large (16 strings for n = 5), so the counting of Section 8.3 does not carry over. In every case computed so far with length at most n (length 4 with n ≤ 9, and f(5, 5)), part (a) is optimal, and so far a gain has only appeared from length n + 1 on, as with projective planes.
- Lemma 4 also says something about the growth rate: collections of length ℓ with ℓ(n − 1) − o(ℓ) strings have lines in only o(ℓ) directions. Simplex codes have no lines at all.
