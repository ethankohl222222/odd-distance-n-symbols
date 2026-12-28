import XorPower

/-!
# Odd numbers of symbols

This file continues `XorPower.lean` and uses its definitions `dist`, `OddSet` and `Largest`.
`f(l, n)` is the largest size of a collection of strings of length `l` over `n` symbols, any two
of which differ in an odd number of places.

The results:

* `upper_all`: for every `n ≥ 1`, `f(l, n) ≤ l(n-1) + 1`. (This bound is due to Füredi, Imolay
  and Schweitzer; the proof here counts sums of vectors, as in `XorPower.lean`.)
* `simplex_largest`: for every odd prime `p` and every `k ≥ 1`, `f(len p k, p) = p^k`, where
  `len p k = 1 + p + ... + p^(k-1)`. The collections are the simplex codes.
* `stack`: put `Q` strings of length `c` over `n` symbols, pairwise at odd distance, in place of
  the `Q` symbols of a collection of length `L`. The result is a collection of length `c L` over
  `n` symbols of the same size.
* `odd_gain`: if `n ≥ 3`, `c` leaves remainder 1 when divided by 4 and `c(n-2) + 2` is an odd
  prime, then `f(c · len (c(n-2)+2) k, n) ≥ (c(n-2)+2)^k` for every `k ≥ 1`.
* `fifteen`: the case `n = 15`, `c = 5`: `f(5 · len 67 k, 15) ≥ 67^k`.
* `table_15`, ..., `table_99`: the same for every row of the table in Section 7.4 of `PROOF.md`.

Besides the definitions in `XorPower.lean`, only `IsPrime` and `len` need to be read.
The file uses only core Lean, without Mathlib.
-/

namespace XorPower

/-! ## Definitions used in the statements -/

/-- `p` is a prime number. -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d < p → 2 ≤ d → p % d ≠ 0

instance (p : Nat) : Decidable (IsPrime p) := by unfold IsPrime; infer_instance

/-- `len p k = 1 + p + ... + p^(k-1)`. -/
def len (p : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => len p k + p ^ k

example : len 67 2 = 68 ∧ len 5 3 = 31 ∧ len 3 3 = 13 := by decide
example : IsPrime 67 ∧ ¬ IsPrime 15 := by decide

/-! ## The upper bound `l(n-1) + 1` for every `n` -/

/-- The bits of `b` itself: in block `i` a single 1, at position `b_i`. -/
def hat (n : Nat) (b : Str) : Vec := enc n b (List.replicate b.length n)

theorem enc_hat (n : Nat) (b : Str) : ∀ x : Str, x.length = b.length → (∀ a ∈ b, a < n) →
    (∀ a ∈ x, a < n) → common (enc n b x) (hat n b) % 2 = dist x b % 2 := by
  induction b with
  | nil =>
    intro x h _ _
    have : x = [] := by simpa using h
    subst this; rfl
  | cons c b ih =>
    intro x h hb hx
    cases x with
    | nil => simp at h
    | cons a x =>
      have hc := hb c (by simp)
      have ha := hx a (by simp)
      have h1 := cell_common n a c n
      have h2 := ih x (by simpa using h) (fun a h => hb a (by simp [h]))
        (fun a h => hx a (by simp [h]))
      unfold hat at h2 ⊢
      simp only [List.length_cons, List.replicate_succ, enc, dist]
      rw [common_append _ _ _ _ (by rw [cell_length, cell_length])]
      have hn1 : ¬ (a = n ∧ a < n) := fun e => by omega
      have hn2 : ¬ (n = c ∧ n < n) := fun e => by omega
      rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_left hc] at h1
      by_cases e : a = c
      · rw [ite_eq_left ⟨e, ha⟩] at h1; rw [ite_eq_left e]; omega
      · rw [ite_eq_right (fun h => e h.1)] at h1; rw [ite_eq_right e]; omega

/-- Recover the chosen subset from a sum, given a vector `w` whose product with every vector of
`L` is 1. -/
def decode' (L : List Vec) (w x : Vec) : List Bool :=
  (L.map fun v => form x v).map fun s => form x w ^^ s

theorem decode'_comb (n l : Nat) (L : List Vec) (w : Vec) (T : List Bool)
    (hT : T.length = L.length) (h : Anti n l L) (hw : ∀ v ∈ L, form v w = true) :
    decode' L w (comb (l * n) L T) = T := by
  have hg : ∀ v ∈ L, Good n l v := fun v hv => (h.1 v hv).1
  unfold decode'
  rw [form_comb n l L T hT h, form_comb_out n l w L T hT hg hw, List.map_map]
  conv => rhs; rw [← List.map_id T]
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp, id]
  cases parity T <;> cases t <;> rfl

/-- If some vector has product 1 with all of them, there are at most `l(n-1)` such vectors. -/
theorem anti_le (n l : Nat) (hn : 1 ≤ n) (L : List Vec) (h : Anti n l L) (w : Vec)
    (hw : ∀ v ∈ L, form v w = true) : L.length ≤ l * (n - 1) := by
  have hg : ∀ v ∈ L, Good n l v := fun v hv => (h.1 v hv).1
  obtain ⟨r, hr⟩ := perm_of_subset ((allChoices L.length).map (comb (l * n) L)) (allGood n l)
    (List.pairwise_map.2 ((nodup_allChoices L.length).imp_of_mem fun hT hT' hne e => hne (by
      rw [← decode'_comb n l L w _ (length_of_mem_allChoices _ _ hT) h hw, e,
        decode'_comb n l L w _ (length_of_mem_allChoices _ _ hT') h hw])))
    (fun x hx => by
      obtain ⟨T, _, rfl⟩ := List.mem_map.1 hx
      exact mem_allGood n l _ (comb_good n l L T hg))
  have hc := hr.length_eq
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [length_allGood, List.length_append, List.length_map, length_allChoices] at hc
  have h1 : 2 ^ L.length ≤ 2 ^ (l * m) := by omega
  have h2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 h1
  simpa using h2

/-- **Upper bound.** For every `n ≥ 1`, no collection has more than `l(n-1) + 1` strings. -/
theorem upper_all (n l : Nat) (hn : 1 ≤ n) (S : List Str) (h : OddSet n l S) :
    S.length ≤ l * (n - 1) + 1 := by
  cases S with
  | nil => simp
  | cons b S =>
    have hA := anti_of_oddSet h
    obtain ⟨hall, hp⟩ := h
    obtain ⟨hbS, _⟩ := List.pairwise_cons.1 hp
    have hbl := hall b (by simp)
    have hw : ∀ v ∈ S.map (enc n b), form v (hat n b) = true := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
      have hxl := hall x (by simp [hx])
      have e := enc_hat n b x (by rw [hxl.1, hbl.1]) hbl.2 hxl.2
      have hd : dist x b % 2 = 1 := by rw [dist_comm]; exact hbS x hx
      unfold form; rw [e, hd]; rfl
    have := anti_le n l hn _ hA _ hw
    simp only [List.length_map] at this
    simp only [List.length_cons]; omega

/-! ## Stacking -/

/-- Replace each symbol `a` by the `a`-th string of `inner`. -/
def stackStr (inner : List Str) : Str → Str
  | [] => []
  | a :: u => inner.getD a [] ++ stackStr inner u

theorem getD_mem {inner : List Str} {a : Nat} (ha : a < inner.length) : inner.getD a [] ∈ inner := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]
  exact List.getElem_mem ha

theorem stackStr_spec {n c Q : Nat} {inner : List Str} (hi : OddSet n c inner)
    (hQ : inner.length = Q) : ∀ u : Str, (∀ a ∈ u, a < Q) →
    (stackStr inner u).length = c * u.length ∧ ∀ s ∈ stackStr inner u, s < n := by
  intro u
  induction u with
  | nil => intro _; simp [stackStr]
  | cons a u ih =>
    intro hu
    have ha : a < inner.length := by rw [hQ]; exact hu a (by simp)
    have h1 := hi.1 _ (getD_mem ha)
    obtain ⟨ih1, ih2⟩ := ih (fun b hb => hu b (by simp [hb]))
    refine ⟨by simp only [stackStr, List.length_append, h1.1, ih1, List.length_cons,
      Nat.mul_succ]; omega, ?_⟩
    intro s hs
    simp only [stackStr, List.mem_append] at hs
    rcases hs with hs | hs
    · exact h1.2 s hs
    · exact ih2 s hs

theorem inner_dist {n c : Nat} {inner : List Str} (hi : OddSet n c inner) {a b : Nat}
    (ha : a < inner.length) (hb : b < inner.length) :
    dist (inner.getD a []) (inner.getD b []) % 2 = if a = b then 0 else 1 := by
  by_cases e : a = b
  · subst e; simp [dist_self]
  · simp only [e, ite_false]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hb]
    simp only [Option.getD_some]
    have hp := List.pairwise_iff_getElem.1 hi.2
    rcases Nat.lt_or_gt_of_ne e with hlt | hlt
    · exact hp a b ha hb hlt
    · rw [dist_comm]; exact hp b a hb ha hlt

theorem stack_dist {n c Q : Nat} {inner : List Str} (hi : OddSet n c inner)
    (hQ : inner.length = Q) : ∀ u v : Str, u.length = v.length → (∀ a ∈ u, a < Q) →
    (∀ a ∈ v, a < Q) → dist (stackStr inner u) (stackStr inner v) % 2 = dist u v % 2 := by
  intro u
  induction u with
  | nil =>
    intro v h _ _
    have : v = [] := by simpa using h.symm
    subst this; rfl
  | cons a u ih =>
    intro v h hu hv
    cases v with
    | nil => simp at h
    | cons b v =>
      have ha : a < inner.length := by rw [hQ]; exact hu a (by simp)
      have hb : b < inner.length := by rw [hQ]; exact hv b (by simp)
      have hla := (hi.1 _ (getD_mem ha)).1
      have hlb := (hi.1 _ (getD_mem hb)).1
      have e := ih v (by simpa using h) (fun x hx => hu x (by simp [hx]))
        (fun x hx => hv x (by simp [hx]))
      simp only [stackStr, dist]
      rw [dist_append _ _ _ _ (by rw [hla, hlb])]
      have h2 := inner_dist hi ha hb
      by_cases hab : a = b
      · simp only [hab, ite_true] at h2 ⊢; omega
      · simp only [hab, ite_false] at h2 ⊢; omega

/-- **Stacking.** If `inner` is a collection of `Q` strings of length `c` over `n` symbols and
`outer` a collection of length `L` over `Q` symbols, then replacing each symbol of `outer` by the
corresponding string of `inner` gives a collection of length `c L` over `n` symbols. -/
theorem stack {n c Q L : Nat} {inner outer : List Str} (hi : OddSet n c inner)
    (hQ : inner.length = Q) (ho : OddSet Q L outer) :
    OddSet n (c * L) (outer.map (stackStr inner)) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2⟩ := stackStr_spec hi hQ u (ho.1 u hu).2
    exact ⟨by rw [h1, (ho.1 u hu).1], h2⟩
  · refine List.pairwise_map.2 (ho.2.imp_of_mem ?_)
    intro u v hu hv huv
    rw [stack_dist hi hQ u v (by rw [(ho.1 u hu).1, (ho.1 v hv).1]) (ho.1 u hu).2 (ho.1 v hv).2]
    exact huv

theorem stack_exists {n c Q L M : Nat} (hi : ∃ inner, OddSet n c inner ∧ inner.length = Q)
    (ho : ∃ outer, OddSet Q L outer ∧ outer.length = M) :
    ∃ S, OddSet n (c * L) S ∧ S.length = M := by
  obtain ⟨inner, hi, hQ⟩ := hi
  obtain ⟨outer, ho, hM⟩ := ho
  exact ⟨_, stack hi hQ ho, by rw [List.length_map, hM]⟩

/-! ## Arithmetic modulo `p` -/

theorem mod_cancel {p : Nat} (hp : 0 < p) (X Y D : Nat) :
    (X + D) % p = (Y + D) % p ↔ X % p = Y % p := by
  constructor
  · intro h
    have key : ∀ Z, (Z + D + (p - D % p)) % p = Z % p := by
      intro Z
      have h1 := Nat.mod_add_div D p
      have h2 := Nat.mod_lt D hp
      have e : Z + D + (p - D % p) = Z + p * (D / p + 1) := by rw [Nat.mul_succ]; omega
      rw [e, Nat.add_mul_mod_self_left]
    rw [← key X, ← key Y, Nat.add_mod (X + D), Nat.add_mod (Y + D), h]
  · intro h
    rw [Nat.add_mod X D, Nat.add_mod Y D, h]

theorem coprime_of_prime {p e : Nat} (hp : IsPrime p) (he : 0 < e) (he' : e < p) :
    Nat.Coprime p e := by
  have hg1 := Nat.gcd_dvd_left p e
  have hg2 := Nat.gcd_dvd_right p e
  have hpos : 0 < Nat.gcd p e := Nat.gcd_pos_of_pos_right p he
  have hle : Nat.gcd p e ≤ e := Nat.le_of_dvd he hg2
  unfold Nat.Coprime
  apply Nat.le_antisymm _ hpos
  apply Nat.le_of_not_lt
  intro h2
  exact hp.2 _ (by omega) h2 (Nat.mod_eq_zero_of_dvd hg1)

theorem prime_cancel {p : Nat} (hp : IsPrime p) {e x y : Nat} (he : 0 < e) (he' : e < p)
    (hx : x < p) (hy : y < p) (h : (e * x) % p = (e * y) % p) : x = y := by
  have hp0 : 0 < p := by have := hp.1; omega
  have key : ∀ x y, x ≤ y → y < p → (e * x) % p = (e * y) % p → x = y := by
    intro x y hxy hy h
    obtain ⟨z, rfl⟩ : ∃ z, y = x + z := ⟨y - x, by omega⟩
    rw [Nat.mul_add] at h
    have h1 : (0 + e * x) % p = (e * z + e * x) % p := by rw [Nat.zero_add, h, Nat.add_comm]
    rw [mod_cancel hp0, Nat.zero_mod] at h1
    have hd : p ∣ e * z := Nat.dvd_of_mod_eq_zero h1.symm
    have hz : p ∣ z := (coprime_of_prime hp he he').dvd_of_dvd_mul_left hd
    have : z = 0 := Nat.eq_zero_of_dvd_of_lt hz (by omega)
    omega
  rcases Nat.le_total x y with hxy | hxy
  · exact key x y hxy hy h
  · exact (key y x hxy hx h.symm).symm

theorem countP_range_eq (p t : Nat) (ht : t < p) :
    (List.range p).countP (fun y => y = t) = 1 := by
  induction p with
  | zero => omega
  | succ p ih =>
    rw [List.range_succ, List.countP_append]
    by_cases e : t = p
    · subst e
      have : (List.range t).countP (fun y => y = t) = 0 :=
        List.countP_eq_zero.2 fun y hy h => by simp at h; have := List.mem_range.1 hy; omega
      simp [this]
    · rw [ih (by omega)]
      have : ¬ p = t := fun h => e h.symm
      simp [this]

/-- A map from `{0, ..., p-1}` to itself without repeated values takes every value once. -/
theorem countP_inj (p : Nat) (g : Nat → Nat) (hg : ∀ x, x < p → g x < p)
    (hinj : ∀ x y, x < p → y < p → g x = g y → x = y) (t : Nat) (ht : t < p) :
    (List.range p).countP (fun x => g x = t) = 1 := by
  have hnd : ((List.range p).map g).Nodup := by
    refine List.pairwise_map.2 ((List.pairwise_lt_range).imp_of_mem ?_)
    intro x y hx hy hxy e
    have := hinj x y (List.mem_range.1 hx) (List.mem_range.1 hy) e
    omega
  obtain ⟨r, hr⟩ := perm_of_subset ((List.range p).map g) (List.range p) hnd
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact List.mem_range.2 (hg y (List.mem_range.1 hy)))
  have hc := hr.length_eq
  simp only [List.length_range, List.length_append, List.length_map] at hc
  have : r = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [this, List.append_nil] at hr
  have e1 : (List.range p).countP (fun x => g x = t) =
      ((List.range p).map g).countP (fun y => y = t) := by
    rw [List.countP_map]; rfl
  rw [e1, ← hr.countP_eq, countP_range_eq p t ht]

/-- For `d ≠ d'` below the prime `p`, exactly one `x < p` has `a + d x = a' + d' x (mod p)`. -/
theorem count_one {p : Nat} (hp : IsPrime p) {d d' : Nat} (hd : d < p) (hd' : d' < p)
    (hne : d ≠ d') (a a' : Nat) :
    (List.range p).countP (fun x => (a + d * x) % p = (a' + d' * x) % p) = 1 := by
  have hp0 : 0 < p := by have := hp.1; omega
  have main : ∀ d d' a a', d < p → d' < p → d' < d →
      (List.range p).countP (fun x => (a + d * x) % p = (a' + d' * x) % p) = 1 := by
    intro d d' a a' hd hd' hlt
    obtain ⟨e, rfl⟩ : ∃ e, d = d' + e := ⟨d - d', by omega⟩
    have he : 0 < e := by omega
    have he' : e < p := by omega
    have step : ∀ x, ((a + (d' + e) * x) % p = (a' + d' * x) % p) ↔
        ((a + e * x) % p = a' % p) := by
      intro x
      rw [show a + (d' + e) * x = (a + e * x) + d' * x by rw [Nat.add_mul]; omega]
      exact mod_cancel hp0 _ _ _
    have e1 : (List.range p).countP (fun x => decide ((a + (d' + e) * x) % p = (a' + d' * x) % p)) =
        (List.range p).countP (fun x => decide ((a + e * x) % p = a' % p)) :=
      List.countP_congr fun x _ => by simpa using step x
    rw [e1]
    refine countP_inj p (fun x => (a + e * x) % p) (fun x _ => Nat.mod_lt _ hp0) ?_ _
      (Nat.mod_lt _ hp0)
    intro x y hx hy hxy
    have h2 : (e * x + a) % p = (e * y + a) % p := by rw [Nat.add_comm, hxy, Nat.add_comm]
    rw [mod_cancel hp0] at h2
    exact prime_cancel hp he he' hx hy h2
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · rw [List.countP_congr (fun x _ => by
      show decide ((a + d * x) % p = (a' + d' * x) % p) = true ↔
        decide ((a' + d' * x) % p = (a + d * x) % p) = true
      simp only [decide_eq_true_eq]; exact eq_comm)]
    exact main d' d a' a hd' hd h
  · exact main d d' a a' hd hd' h

/-! ## Simplex codes -/

/-- All strings of length `k` over the symbols `0, ..., p-1`. -/
def vecs (p : Nat) : Nat → List Str
  | 0 => [[]]
  | k + 1 => (List.range p).flatMap fun x => (vecs p k).map (x :: ·)

/-- The sum of the products of corresponding entries. -/
def dot : Str → Str → Nat
  | a :: u, b :: v => a * b + dot u v
  | _, _ => 0

/-- The simplex code word of the message `m`: the values, modulo `p`, of the linear form `m` at
one point on each line through the origin. -/
def word (p : Nat) : Str → Str
  | [] => []
  | c :: m => word p m ++ (vecs p m.length).map fun h => (c + dot m h) % p

/-- The simplex code of dimension `k` over the integers modulo `p`. -/
def simplexCode (p k : Nat) : List Str := (vecs p k).map (word p)

example : simplexCode 3 2 = [[0, 0, 0, 0], [1, 0, 1, 2], [2, 0, 2, 1], [0, 1, 1, 1], [1, 1, 2, 0],
    [2, 1, 0, 2], [0, 2, 2, 2], [1, 2, 0, 1], [2, 2, 1, 0]] := by decide

theorem length_vecs (p : Nat) : ∀ k, (vecs p k).length = p ^ k
  | 0 => rfl
  | k + 1 => by
    rw [vecs, length_flatMap_const _ (p ^ k) _ (by intro x _; simp [length_vecs p k]),
      List.length_range, Nat.pow_succ, Nat.mul_comm]

theorem mem_vecs (p : Nat) : ∀ k, ∀ u ∈ vecs p k, u.length = k ∧ ∀ a ∈ u, a < p
  | 0, u, h => by simp [vecs] at h; simp [h]
  | k + 1, u, h => by
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    obtain ⟨h1, h2⟩ := mem_vecs p k t ht
    refine ⟨by simp [h1], fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact List.mem_range.1 hx
    · exact h2 a ha

theorem cons_of_mem_vecs (p k : Nat) (u : Str) (h : u ∈ vecs p (k + 1)) :
    ∃ x t, u = x :: t ∧ x < p ∧ t ∈ vecs p k := by
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
  exact ⟨x, t, rfl, List.mem_range.1 hx, ht⟩

theorem nodup_vecs (p : Nat) : ∀ k, (vecs p k).Nodup
  | 0 => by simp [vecs]
  | k + 1 => by
    refine List.pairwise_flatMap.2 ⟨fun x _ => ?_, ?_⟩
    · exact List.pairwise_map.2 ((nodup_vecs p k).imp fun h e => h (by simpa using e))
    · refine (List.pairwise_lt_range).imp ?_
      intro x y hxy u hu v hv e
      obtain ⟨u', _, rfl⟩ := List.mem_map.1 hu
      obtain ⟨v', _, rfl⟩ := List.mem_map.1 hv
      simp at e; omega

theorem length_word (p : Nat) : ∀ m : Str, (word p m).length = len p m.length
  | [] => rfl
  | c :: m => by simp [word, length_word p m, length_vecs, len]

theorem word_lt (p : Nat) (hp : 0 < p) : ∀ m : Str, ∀ a ∈ word p m, a < p
  | [] => by simp [word]
  | c :: m => by
    intro a ha
    simp only [word, List.mem_append, List.mem_map] at ha
    rcases ha with ha | ⟨h, _, rfl⟩
    · exact word_lt p hp m a ha
    · exact Nat.mod_lt _ hp

theorem dist_map (F G : Str → Nat) : ∀ l : List Str,
    dist (l.map F) (l.map G) = l.countP fun h => decide (F h ≠ G h)
  | [] => rfl
  | h :: l => by
    rw [List.map_cons, List.map_cons, dist, dist_map F G l, List.countP_cons]
    by_cases e : F h = G h <;> simp [e] <;> omega

theorem sum_const (l : List Nat) (f : Nat → Nat) (K : Nat) (h : ∀ x ∈ l, f x = K) :
    (l.map f).sum = l.length * K := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, h x (by simp), ih fun y hy => h y (by simp [hy]),
      List.length_cons, Nat.succ_mul]; omega

theorem sum_ite (l : List Nat) (P : Nat → Prop) [DecidablePred P] (K : Nat) :
    (l.map fun x => if P x then K else 0).sum = K * l.countP fun x => decide (P x) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
    by_cases e : P x <;> simp [e, Nat.mul_add] <;> omega

theorem dot_cons (c x : Nat) (m h : Str) : dot (c :: m) (x :: h) = c * x + dot m h := rfl

/-- Two different messages and any constants `a`, `a'`: the two affine forms agree, modulo `p`, at
`p^(j-1)` of the `p^j` points. -/
theorem count_eq {p : Nat} (hp : IsPrime p) : ∀ j (m m' : Str), m ∈ vecs p j → m' ∈ vecs p j →
    m ≠ m' → ∀ a a', (vecs p j).countP
      (fun h => decide ((a + dot m h) % p = (a' + dot m' h) % p)) = p ^ (j - 1) := by
  have hp0 : 0 < p := by have := hp.1; omega
  intro j
  induction j with
  | zero =>
    intro m m' hm hm' hne
    simp [vecs] at hm hm'
    exact absurd (hm.trans hm'.symm) hne
  | succ j ih =>
    intro m m' hm hm' hne a a'
    obtain ⟨d, m1, rfl, hd, hm1⟩ := cons_of_mem_vecs p j m hm
    obtain ⟨d', m1', rfl, hd', hm1'⟩ := cons_of_mem_vecs p j m' hm'
    rw [vecs, List.countP_flatMap]
    have inner : ∀ x, ((vecs p j).map (x :: ·)).countP
        (fun h => decide ((a + dot (d :: m1) h) % p = (a' + dot (d' :: m1') h) % p)) =
        (vecs p j).countP (fun h => decide (((a + d * x) + dot m1 h) % p =
          ((a' + d' * x) + dot m1' h) % p)) := by
      intro x
      rw [List.countP_map]
      refine List.countP_congr fun h _ => ?_
      show decide ((a + dot (d :: m1) (x :: h)) % p = (a' + dot (d' :: m1') (x :: h)) % p) = true ↔
        decide (((a + d * x) + dot m1 h) % p = ((a' + d' * x) + dot m1' h) % p) = true
      rw [dot_cons, dot_cons, Nat.add_assoc, Nat.add_assoc]
    by_cases e : m1 = m1'
    · subst e
      have hdd : d ≠ d' := fun h => hne (by rw [h])
      have each : ∀ x, ((vecs p j).map (x :: ·)).countP
          (fun h => decide ((a + dot (d :: m1) h) % p = (a' + dot (d' :: m1) h) % p)) =
          if (a + d * x) % p = (a' + d' * x) % p then p ^ j else 0 := by
        intro x
        rw [inner x]
        by_cases c : (a + d * x) % p = (a' + d' * x) % p
        · rw [ite_eq_left c, ← length_vecs p j]
          exact List.countP_eq_length.2 fun h _ => by
            simpa using (mod_cancel hp0 _ _ _).2 c
        · rw [ite_eq_right c]
          exact List.countP_eq_zero.2 fun h _ hh => c (by
            simpa using (mod_cancel hp0 _ _ _).1 (by simpa using hh))
      have hsum : ((List.range p).map fun x => ((vecs p j).map (x :: ·)).countP
          (fun h => decide ((a + dot (d :: m1) h) % p = (a' + dot (d' :: m1) h) % p))) =
          (List.range p).map fun x => if (a + d * x) % p = (a' + d' * x) % p then p ^ j else 0 :=
        List.map_congr_left fun x _ => each x
      simp only [Function.comp_def] at hsum ⊢
      rw [hsum, sum_ite, count_one hp hd hd' hdd a a']
      simp
    · have hj : 1 ≤ j := by
        cases j with
        | zero =>
          simp [vecs] at hm1 hm1'
          exact absurd (hm1.trans hm1'.symm) e
        | succ j => omega
      have each : ∀ x ∈ List.range p, ((vecs p j).map (x :: ·)).countP
          (fun h => decide ((a + dot (d :: m1) h) % p = (a' + dot (d' :: m1') h) % p)) =
          p ^ (j - 1) := by
        intro x _
        rw [inner x]
        exact ih m1 m1' hm1 hm1' e _ _
      simp only [Function.comp_def]
      rw [sum_const _ _ _ each, List.length_range]
      rw [show j + 1 - 1 = (j - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]

/-- Two different code words differ in exactly `p^(k-1)` places. -/
theorem word_dist {p : Nat} (hp : IsPrime p) : ∀ k (m m' : Str), m ∈ vecs p k →
    m' ∈ vecs p k → m ≠ m' → dist (word p m) (word p m') = p ^ (k - 1) := by
  have hp0 : 0 < p := by have := hp.1; omega
  intro k
  induction k with
  | zero =>
    intro m m' hm hm' hne
    simp [vecs] at hm hm'
    exact absurd (hm.trans hm'.symm) hne
  | succ k ih =>
    intro m m' hm hm' hne
    obtain ⟨c, mt, rfl, hc, hmt⟩ := cons_of_mem_vecs p k m hm
    obtain ⟨c', mt', rfl, hc', hmt'⟩ := cons_of_mem_vecs p k m' hm'
    have hl := (mem_vecs p k mt hmt).1
    have hl' := (mem_vecs p k mt' hmt').1
    simp only [word, hl, hl']
    rw [dist_append _ _ _ _ (by rw [length_word, length_word, hl, hl']), dist_map]
    have htot := List.length_eq_countP_add_countP
      (fun h => decide ((c + dot mt h) % p = (c' + dot mt' h) % p)) (l := vecs p k)
    rw [length_vecs] at htot
    have hne' : (vecs p k).countP (fun h => decide ((c + dot mt h) % p ≠ (c' + dot mt' h) % p)) =
        (vecs p k).countP (fun h => decide ¬ (decide ((c + dot mt h) % p =
          (c' + dot mt' h) % p) = true)) :=
      List.countP_congr fun h _ => by simp
    rw [hne']
    by_cases e : mt = mt'
    · subst e
      have hcc : c ≠ c' := fun h => hne (by rw [h])
      have h0 : (vecs p k).countP (fun h => decide ((c + dot mt h) % p = (c' + dot mt h) % p)) = 0 :=
        List.countP_eq_zero.2 fun h _ hh => hcc (by
          have := (mod_cancel hp0 c c' (dot mt h)).1 (by simpa using hh)
          rwa [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at this)
      rw [dist_self]
      simp only [Nat.add_sub_cancel]
      omega
    · have h1 := ih mt mt' hmt hmt' e
      have h2 := count_eq hp k mt mt' hmt hmt' e c c'
      have hk : 1 ≤ k := by
        cases k with
        | zero =>
          simp [vecs] at hmt hmt'
          exact absurd (hmt.trans hmt'.symm) e
        | succ k => omega
      have h3 : p ^ (k - 1) ≤ p ^ k := Nat.pow_le_pow_right hp0 (by omega)
      rw [h1]
      simp only [Nat.add_sub_cancel]
      omega

theorem odd_pow {p : Nat} (hp : p % 2 = 1) (k : Nat) : p ^ k % 2 = 1 := by
  rw [Nat.pow_mod, hp, Nat.one_pow]

/-- **Simplex codes.** For an odd prime `p` and `k ≥ 1`, the simplex code is a collection of `p^k`
strings of length `len p k` over `p` symbols, any two of which differ in `p^(k-1)` places. -/
theorem simplex (p k : Nat) (hp : IsPrime p) (hodd : p % 2 = 1) :
    OddSet p (len p k) (simplexCode p k) ∧ (simplexCode p k).length = p ^ k := by
  have hp0 : 0 < p := by have := hp.1; omega
  refine ⟨⟨?_, ?_⟩, by simp [simplexCode, length_vecs]⟩
  · intro u hu
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hu
    exact ⟨by rw [length_word, (mem_vecs p k m hm).1], word_lt p hp0 m⟩
  · refine List.pairwise_map.2 ((nodup_vecs p k).imp_of_mem ?_)
    intro m m' hm hm' hne
    rw [word_dist hp k m m' hm hm' hne]
    exact odd_pow hodd _

theorem len_mul (p : Nat) (hp : 1 ≤ p) : ∀ k, len p k * (p - 1) + 1 = p ^ k
  | 0 => by simp [len]
  | k + 1 => by
    have ih := len_mul p hp k
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [len, Nat.add_mul, Nat.pow_succ, Nat.mul_succ]
    omega

/-- **Exact values.** For an odd prime `p` and `k ≥ 1`, `f(len p k, p) = p^k`. -/
theorem simplex_largest (p k : Nat) (hp : IsPrime p) (hodd : p % 2 = 1) :
    Largest p (len p k) (p ^ k) := by
  obtain ⟨h1, h2⟩ := simplex p k hp hodd
  refine ⟨⟨_, h1, h2⟩, fun S hS => ?_⟩
  have := upper_all p (len p k) (by have := hp.1; omega) S hS
  rwa [len_mul p (by have := hp.1; omega) k] at this

/-! ## Odd numbers of symbols that are not prime powers -/

/-- **Stacking simplex codes.** If `n ≥ 3`, `c = 1 (mod 4)` and `Q = c(n-2) + 2` is an odd prime,
then for every `k` there are `Q^k` strings of length `c · len Q k` over `n` symbols, pairwise at
odd distance. As `k` grows, the ratio of size to length tends to `(Q - 1)/c = n - 2 + 1/c`. -/
theorem odd_gain (n c k : Nat) (hn : 3 ≤ n) (hc : c % 4 = 1)
    (hQ : IsPrime (c * (n - 2) + 2)) (hQo : (c * (n - 2) + 2) % 2 = 1) :
    ∃ S, OddSet n (c * len (c * (n - 2) + 2) k) S ∧ S.length = (c * (n - 2) + 2) ^ k := by
  have hi := lower n c hn (by omega)
  rw [show extra c = 2 from extra_mod c 1 (by omega)] at hi
  obtain ⟨h1, h2⟩ := simplex _ k hQ hQo
  exact stack_exists hi ⟨_, h1, h2⟩

/-- **Fifteen symbols.** `67^k` strings of length `5 · len 67 k`, pairwise at odd distance. -/
theorem fifteen (k : Nat) : ∃ S, OddSet 15 (5 * len 67 k) S ∧ S.length = 67 ^ k :=
  odd_gain 15 5 k (by decide) (by decide) (by decide +kernel) (by decide)

/-! ### Every row of the table in Section 7.4 of `PROOF.md`

For each `n`, there are `Q^k` strings of length `c · len Q k` over `n` symbols, pairwise at odd
distance, so the growth rate for `n` symbols is at least `(Q - 1)/c = n - 2 + 1/c`. -/

theorem table_15 (k : Nat) : ∃ S, OddSet 15 (5 * len 67 k) S ∧ S.length = 67 ^ k :=
  odd_gain 15 5 k (by decide) (by decide) (by decide +kernel) (by decide)
theorem table_21 (k : Nat) : ∃ S, OddSet 21 (5 * len 97 k) S ∧ S.length = 97 ^ k :=
  odd_gain 21 5 k (by decide) (by decide) (by decide +kernel) (by decide)
theorem table_33 (k : Nat) : ∃ S, OddSet 33 (5 * len 157 k) S ∧ S.length = 157 ^ k :=
  odd_gain 33 5 k (by decide) (by decide) (by decide +kernel) (by decide)
theorem table_35 (k : Nat) : ∃ S, OddSet 35 (5 * len 167 k) S ∧ S.length = 167 ^ k :=
  odd_gain 35 5 k (by decide) (by decide) (by decide +kernel) (by decide)
theorem table_39 (k : Nat) : ∃ S, OddSet 39 (17 * len 631 k) S ∧ S.length = 631 ^ k :=
  odd_gain 39 17 k (by decide) (by decide) (by decide +kernel) (by decide)
theorem table_45 (k : Nat) : ∃ S, OddSet 45 (9 * len 389 k) S ∧ S.length = 389 ^ k :=
  odd_gain 45 9 k (by decide) (by decide) (by decide +kernel) (by decide)
theorem table_51 (k : Nat) : ∃ S, OddSet 51 (9 * len 443 k) S ∧ S.length = 443 ^ k :=
  odd_gain 51 9 k (by decide) (by decide) (by decide +kernel) (by decide)
theorem table_55 (k : Nat) : ∃ S, OddSet 55 (9 * len 479 k) S ∧ S.length = 479 ^ k :=
  odd_gain 55 9 k (by decide) (by decide) (by decide +kernel) (by decide)
theorem table_57 (k : Nat) : ∃ S, OddSet 57 (5 * len 277 k) S ∧ S.length = 277 ^ k :=
  odd_gain 57 5 k (by decide) (by decide) (by decide +kernel) (by decide)
theorem table_63 (k : Nat) : ∃ S, OddSet 63 (5 * len 307 k) S ∧ S.length = 307 ^ k :=
  odd_gain 63 5 k (by decide) (by decide) (by decide +kernel) (by decide)
theorem table_65 (k : Nat) : ∃ S, OddSet 65 (5 * len 317 k) S ∧ S.length = 317 ^ k :=
  odd_gain 65 5 k (by decide) (by decide) (by decide +kernel) (by decide)
theorem table_69 (k : Nat) : ∃ S, OddSet 69 (5 * len 337 k) S ∧ S.length = 337 ^ k :=
  odd_gain 69 5 k (by decide) (by decide) (by decide +kernel) (by decide)
theorem table_75 (k : Nat) : ∃ S, OddSet 75 (5 * len 367 k) S ∧ S.length = 367 ^ k :=
  odd_gain 75 5 k (by decide) (by decide) (by decide +kernel) (by decide)
theorem table_77 (k : Nat) : ∃ S, OddSet 77 (9 * len 677 k) S ∧ S.length = 677 ^ k :=
  odd_gain 77 9 k (by decide) (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 20000 in
theorem table_85 (k : Nat) : ∃ S, OddSet 85 (33 * len 2741 k) S ∧ S.length = 2741 ^ k :=
  odd_gain 85 33 k (by decide) (by decide) (by decide +kernel) (by decide)
theorem table_87 (k : Nat) : ∃ S, OddSet 87 (17 * len 1447 k) S ∧ S.length = 1447 ^ k :=
  odd_gain 87 17 k (by decide) (by decide) (by decide +kernel) (by decide)
theorem table_91 (k : Nat) : ∃ S, OddSet 91 (21 * len 1871 k) S ∧ S.length = 1871 ^ k :=
  odd_gain 91 21 k (by decide) (by decide) (by decide +kernel) (by decide)
theorem table_93 (k : Nat) : ∃ S, OddSet 93 (5 * len 457 k) S ∧ S.length = 457 ^ k :=
  odd_gain 93 5 k (by decide) (by decide) (by decide +kernel) (by decide)
theorem table_95 (k : Nat) : ∃ S, OddSet 95 (5 * len 467 k) S ∧ S.length = 467 ^ k :=
  odd_gain 95 5 k (by decide) (by decide) (by decide +kernel) (by decide)
theorem table_99 (k : Nat) : ∃ S, OddSet 99 (5 * len 487 k) S ∧ S.length = 487 ^ k :=
  odd_gain 99 5 k (by decide) (by decide) (by decide +kernel) (by decide)

/-- Length 340 over 15 symbols: 4489 strings. The construction of `XorPower.lean` gives 4421. -/
example : ∃ S, OddSet 15 340 S ∧ S.length = 4489 := fifteen 2

example : Largest 5 31 125 := simplex_largest 5 3 (by decide) (by decide)
example : Largest 3 13 27 := simplex_largest 3 3 (by decide) (by decide)
example : Largest 67 68 4489 := simplex_largest 67 2 (by decide) (by decide)

#print axioms upper_all
#print axioms simplex_largest
#print axioms fifteen
#print axioms odd_gain
#print axioms table_85

end XorPower
