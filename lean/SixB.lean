/-
  Length 6, the combinatorial part: Lemma A, Lemma 9 (some place has no private symbol).
-/
import Six

set_option linter.unusedSimpArgs false

namespace XorPower

/-! ## Changing one symbol -/

theorem sym_set_self {x : Str} {i : Nat} (hi : i < x.length) (c : Nat) : sym (x.set i c) i = c := by
  simp [sym, List.getD_eq_getElem?_getD, List.getElem?_set, hi]

theorem sym_set_ne (x : Str) {i j : Nat} (h : i ≠ j) (c : Nat) : sym (x.set i c) j = sym x j := by
  simp [sym, List.getD_eq_getElem?_getD, List.getElem?_set, h]

/-- Two copies of `x` with different symbols in place `p` are at distance 1. -/
theorem dist_set_two {x : Str} {p c c' : Nat} (hp : p < x.length) (hc : c ≠ c')
    (hc' : c' ≠ sym x p) : dist (x.set p c) (x.set p c') = 1 := by
  have e := dist_set x (x.set p c') p c (by simp) hp
  rw [sym_set_self hp] at e
  have e2 : dist x (x.set p c') = 1 := by rw [dist_comm]; exact dist_set_self hp hc'
  rw [e2] at e
  simp [hc', Ne.symm hc] at e
  omega

/-- Changing `x` at `p` and `x'` at `q ≠ p` keeps their distance, if all four symbols involved
differ in the right way. -/
theorem dist_set_set {x x' : Str} {p q c c' : Nat} (hpq : p ≠ q) (hl : x'.length = x.length)
    (hp : p < x.length) (hq : q < x.length) (h1 : sym x' p ≠ sym x p) (h2 : sym x' p ≠ c)
    (h3 : sym x q ≠ sym x' q) (h4 : sym x q ≠ c') :
    dist (x.set p c) (x'.set q c') = dist x x' := by
  have e1 := dist_set x (x'.set q c') p c (by simp [hl]) hp
  rw [sym_set_ne x' (Ne.symm hpq)] at e1
  simp only [h1, h2, ite_false] at e1
  have e2 := dist_set x' x q c' (by rw [hl]) (by rw [hl]; exact hq)
  simp only [h3, h4, ite_false] at e2
  rw [dist_comm x (x'.set q c'), dist_comm x' x] at *
  omega

/-- The distance from a string of `S` to a copy of `x` with a new symbol at `p`, where `x` has a
private symbol at `p`. -/
theorem dist_new_copy {n l : Nat} {S : List Str} (h : OddSet n l S) {x z : Str} (hx : x ∈ S)
    (hz : z ∈ S) {p c : Nat} (hp : p < l) (hc : n ≤ c) (h1 : freq S p (sym x p) = 1) :
    dist z (x.set p c) % 2 = 1 := by
  have lx := (h.1 x hx).1
  have lz := (h.1 z hz).1
  have hxp : sym x p < n := sym_lt (h.1 x hx).2 (by rw [lx]; exact hp)
  have hzp : sym z p < n := sym_lt (h.1 z hz).2 (by rw [lz]; exact hp)
  by_cases e : z = x
  · subst e; rw [dist_comm, dist_set_self (by rw [lx]; exact hp) (by omega)]
  · have hne : sym z p ≠ sym x p := fun e' => e (private_unique hx h1 hz e')
    have e1 := dist_set x z p c (by rw [lz, lx]) (by rw [lx]; exact hp)
    have hc' : sym z p ≠ c := by omega
    simp only [hne, hc', ite_false] at e1
    rw [dist_comm]
    have := odd_of_mem h hx hz (Ne.symm e)
    omega

/-! ## Lemma A -/

theorem length_one_of_all {l : List α} (hn : l.Nodup) {x : α} (hx : x ∈ l) (hall : ∀ y ∈ l, y = x) :
    l.length = 1 := by
  match l, hn, hx, hall with
  | [], _, hx, _ => simp at hx
  | [_], _, _, _ => rfl
  | a :: b :: t, hn, _, hall =>
    have ha := hall a (by simp)
    have hb := hall b (by simp)
    subst ha
    exact absurd (by simp [hb]) (List.nodup_cons.1 hn).1

/-- **Lemma A.** If two strings of `S` differ in exactly one place, their symbols there are
private. -/
theorem lemmaA_set {n l : Nat} {S : List Str} (h : OddSet n l S) {x : Str} (hx : x ∈ S) {p c : Nat}
    (hp : p < l) (hc : c ≠ sym x p) (hy : x.set p c ∈ S) : freq S p (sym x p) = 1 := by
  have lx := (h.1 x hx).1
  have all : ∀ w ∈ S, sym w p = sym x p → w = x := by
    intro w hw e
    apply Classical.byContradiction; intro hwx
    have hwy : w ≠ x.set p c := fun e' => by
      rw [e', sym_set_self (by rw [lx]; exact hp)] at e; exact hc e
    have o1 := odd_of_mem h hx hw (Ne.symm hwx)
    have o2 := odd_of_mem h hy hw (Ne.symm hwy)
    have e1 := dist_set x w p c (by rw [(h.1 w hw).1, lx]) (by rw [lx]; exact hp)
    simp only [e, ite_true, Ne.symm hc, ite_false] at e1
    omega
  rw [freq_eq, List.countP_eq_length_filter]
  apply length_one_of_all ((nodup_of_oddSet h).filter _) (x := x)
  · exact List.mem_filter.2 ⟨hx, by simp⟩
  · intro w hw
    obtain ⟨hw1, hw2⟩ := List.mem_filter.1 hw
    exact all w hw1 (by simpa using hw2)

section six
variable {n : Nat} {S : List Str} (h : OddSet n 6 S)

include h in
/-- Two strings with private symbols at the same place agree at all other places. -/
theorem private_pair (hn : n % 4 = 2) (hn6 : 6 ≤ n) (hS : S.length = 6 * (n - 2)) {x y : Str}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) {p : Nat} (hp : p < 6)
    (h1 : freq S p (sym x p) = 1) (h2 : freq S p (sym y p) = 1) {q : Nat} (hq : q < 6)
    (hqp : q ≠ p) : sym x q = sym y q := by
  have ha := sym_lt_n h hx hp
  have hb := sym_lt_n h hy hp
  have hab : sym x p ≠ sym y p := fun e => hxy (private_unique hy h2 hx e)
  obtain ⟨c', hc'3, hc'x, hc'y⟩ := lt_three_other (sym x q) (sym y q)
  have al0 := lemma8b h hn hn6 hS hp ha hb hab (by rw [h1]) (by rw [h2]) (by rw [h1, h2])
  have al := al0 q (sym x q) c' hq hqp (sym_lt_n h hx hq) (by omega)
  rw [countP_dab_and hab, countP_dab_and hab, cnt2_private hx h1, cnt2_private hx h1,
    cnt2_private hy h2, cnt2_private hy h2] at al
  apply Classical.byContradiction; intro hne
  have : ¬ (sym y q = sym x q) := fun e => hne e.symm
  simp [this, Ne.symm hc'x, Ne.symm hc'y] at al

include h in
/-- Two of the new strings in Lemma 9 are at odd distance. -/
theorem new_pair (hn : n % 4 = 2) (hn10 : 10 ≤ n) (hS : S.length = 6 * (n - 2))
    {xs : Nat → Str} (hxs : ∀ p, p < 6 → xs p ∈ S ∧ freq S p (sym (xs p) p) = 1)
    {i j : Nat} (hi : i < 12) (hj : j < 12) (hij : i < j) :
    dist ((xs (i / 2)).set (i / 2) (n + i % 2)) ((xs (j / 2)).set (j / 2) (n + j % 2)) % 2 = 1 := by
  have hp : i / 2 < 6 := by omega
  have hq : j / 2 < 6 := by omega
  obtain ⟨hx, h1⟩ := hxs (i / 2) hp
  obtain ⟨hx', h2⟩ := hxs (j / 2) hq
  have lx := (h.1 _ hx).1
  have lx' := (h.1 _ hx').1
  by_cases e : i / 2 = j / 2
  · rw [← e]
    rw [dist_set_two (by rw [lx]; exact hp) (by omega)
      (by have := sym_lt_n h hx hp; omega)]
  · have hne : xs (i / 2) ≠ xs (j / 2) := by
      intro e'
      have h2' := h2; rw [← e'] at h2'
      exact lemma8d h hn hn10 hS hx hp hq e h1 h2'
    have a1 : sym (xs (j / 2)) (i / 2) ≠ sym (xs (i / 2)) (i / 2) := fun e' =>
      hne (private_unique hx h1 hx' e').symm
    have a3 : sym (xs (i / 2)) (j / 2) ≠ sym (xs (j / 2)) (j / 2) := fun e' =>
      hne (private_unique hx' h2 hx e')
    have b1 := sym_lt_n h hx' hp
    have b2 := sym_lt_n h hx hq
    rw [dist_set_set e (by rw [lx, lx']) (by rw [lx]; exact hp) (by rw [lx]; exact hq) a1
      (by omega) a3 (by omega)]
    exact odd_of_mem h hx hx' hne

include h in
/-- **Lemma 9.** Some place has no private symbol. -/
theorem lemma9 (hn : n % 4 = 2) (hn10 : 10 ≤ n) (hS : S.length = 6 * (n - 2)) :
    ∃ p, p < 6 ∧ ∀ c, c < n → freq S p c ≠ 1 := by
  apply Classical.byContradiction; intro hno
  have X : ∀ p, p < 6 → ∃ x, x ∈ S ∧ freq S p (sym x p) = 1 := by
    intro p hp
    apply Classical.byContradiction; intro hnx
    apply hno; refine ⟨p, hp, fun c hc e => ?_⟩
    have hpos : 0 < freq S p c := by omega
    rw [freq_eq, List.countP_pos_iff] at hpos
    obtain ⟨x, hx, hxc⟩ := hpos
    simp only [decide_eq_true_eq] at hxc
    exact hnx ⟨x, hx, by rw [hxc]; exact e⟩
  let xs : Nat → Str := fun p => if hp : p < 6 then Classical.choose (X p hp) else []
  have hxs : ∀ p, p < 6 → xs p ∈ S ∧ freq S p (sym (xs p) p) = 1 := fun p hp => by
    simp only [xs, hp, dite_true]; exact Classical.choose_spec (X p hp)
  let y : Nat → Str := fun i => (xs (i / 2)).set (i / 2) (n + i % 2)
  have hS' : OddSet (n + 2) 6 (S ++ (List.range 12).map y) := by
    constructor
    · intro u hu
      rcases List.mem_append.1 hu with hu | hu
      · exact ⟨(h.1 u hu).1, fun a ha => by have := (h.1 u hu).2 a ha; omega⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
        have hi' : i < 12 := List.mem_range.1 hi
        have hx := (hxs (i / 2) (by omega)).1
        refine ⟨by simp [y, (h.1 _ hx).1], fun a ha => ?_⟩
        rcases List.mem_or_eq_of_mem_set ha with ha | ha
        · have := (h.1 _ hx).2 a ha; omega
        · omega
    · rw [List.pairwise_append]
      refine ⟨h.2, ?_, ?_⟩
      · rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := 12))
        intro i j hi hj hij
        exact new_pair h hn hn10 hS hxs (List.mem_range.1 hi) (List.mem_range.1 hj) hij
      · intro u hu v hv
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
        have hj' : j < 12 := List.mem_range.1 hj
        obtain ⟨hx, h1⟩ := hxs (j / 2) (by omega)
        exact dist_new_copy h hx hu (by omega) (by omega) h1
  have hlen : (S ++ (List.range 12).map y).length = 6 * n := by
    simp only [List.length_append, List.length_map, List.length_range, hS]; omega
  obtain ⟨k, hk⟩ : ∃ k, n + 2 = 4 * k := ⟨(n + 2) / 4, by omega⟩
  rw [hk] at hS'
  have := upper_four_two k 6 (by omega) (by decide) _ hS'
  rw [hlen] at this
  omega

end six

/-! ## Lemma 11: counting -/

theorem sumTo_mono {f g : Nat → Nat} : ∀ k, (∀ j, j < k → f j ≤ g j) → sumTo f k ≤ sumTo g k
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
    have := sumTo_mono k fun j hj => h j (by omega)
    have := h k (by omega)
    simp only [sumTo]; omega

theorem sumTo_const (c : Nat) : ∀ k, sumTo (fun _ => c) k = c * k
  | 0 => rfl
  | k + 1 => by simp only [sumTo, sumTo_const c k]; rw [Nat.mul_succ]

theorem sumTo_mul (c : Nat) (f : Nat → Nat) : ∀ k, sumTo (fun j => c * f j) k = c * sumTo f k
  | 0 => rfl
  | k + 1 => by simp only [sumTo, sumTo_mul c f k]; rw [Nat.mul_add]

theorem sumTo_one_eq (u : Nat) : ∀ k, u < k → sumTo (fun c => if c = u then 1 else 0) k = 1 := by
  intro k hk
  rw [sumTo_single _ k u hk fun j _ hj => by simp [hj]]
  simp

theorem sumTo_two_eq {u w k : Nat} (hu : u < k) (hw : w < k) (huw : u ≠ w) :
    sumTo (fun c => if c = u ∨ c = w then 1 else 0) k = 2 := by
  have e : ∀ j, j < k → (if j = u ∨ j = w then 1 else 0) =
      (if j = u then 1 else 0) + (if j = w then 1 else 0) := by
    intro j _
    by_cases h1 : j = u <;> by_cases h2 : j = w <;> simp [h1, h2] <;> omega
  rw [sumTo_congr k e, sumTo_add, sumTo_one_eq u k hu, sumTo_one_eq w k hw]

/-- The number of symbols at `p` that occur exactly `k` times. -/
def numF (S : List Str) (p n k : Nat) : Nat := sumTo (fun c => if freq S p c = k then 1 else 0) n

section lemma11
variable {n : Nat} {S : List Str} (h : OddSet n 6 S)

include h in
/-- **Lemma 11.** If no symbol is private at `p`, then at least five symbols occur exactly three
times there. The facts of Lemma 10 that it uses are hypotheses here. -/
theorem lemma11 (hn : n % 4 = 2) (hn10 : 10 ≤ n) (hS : S.length = 6 * (n - 2)) {p : Nat}
    (hp : p < 6) (hpriv : ∀ c, c < n → freq S p c ≠ 1) (h10a : numF S p n 5 ≤ 3)
    (h10b : 3 ≤ numF S p n 3 → ∀ c, c < n → freq S p c ≠ 7) : 5 ≤ numF S p n 3 := by
  have hn6 : 6 ≤ n := by omega
  have hsum := sumTo_freq p n S fun x hx => sym_lt_n h hx hp
  rw [hS] at hsum
  unfold numF at *
  generalize hN : sumTo (fun c => if freq S p c = 3 then 1 else 0) n = N at *
  generalize hM : sumTo (fun c => if freq S p c = 5 then 1 else 0) n = M at *
  rcases lemma8a h hn hn6 hS hp with allp | ⟨u, w, hu, hw, huw, eu, ew, oth⟩
  · -- all symbols occur an odd number of times
    generalize hL : sumTo (fun c => if freq S p c % 4 = 1 then 1 else 0) n = L
    have b1 : sumTo (fun c => 7 + 2 * (if freq S p c % 4 = 1 then 1 else 0)) n ≤
        sumTo (fun c => freq S p c + 4 * (if freq S p c = 3 then 1 else 0) +
          4 * (if freq S p c = 5 then 1 else 0)) n := by
      apply sumTo_mono; intro c hc
      have := allp c hc; have := hpriv c hc
      by_cases h3 : freq S p c = 3
      · simp [h3]
      · by_cases h5 : freq S p c = 5
        · simp [h5]
        · simp only [h3, h5, ite_false]; split <;> omega
    rw [sumTo_add, sumTo_const, sumTo_mul, hL, sumTo_add, sumTo_add, sumTo_mul, sumTo_mul,
      hsum, hN, hM] at b1
    have hML : M ≤ L := by
      rw [← hM, ← hL]; apply sumTo_mono; intro c _
      by_cases h5 : freq S p c = 5 <;> simp [h5] <;> (try split) <;> omega
    have hN3 : 3 ≤ N := by omega
    have no7 := h10b hN3
    have b2 : sumTo (fun _ => 11) n ≤
        sumTo (fun c => freq S p c + 8 * (if freq S p c = 3 then 1 else 0) +
          4 * (if freq S p c = 5 then 1 else 0) + 2 * (if freq S p c % 4 = 1 then 1 else 0)) n := by
      apply sumTo_mono; intro c hc
      have := allp c hc; have := hpriv c hc; have := no7 c hc
      by_cases h3 : freq S p c = 3
      · simp [h3]
      · by_cases h5 : freq S p c = 5
        · simp [h5]
        · simp only [h3, h5, ite_false]; split <;> omega
    rw [sumTo_const, sumTo_add, sumTo_add, sumTo_add, sumTo_mul, sumTo_mul, sumTo_mul, hsum, hN, hM,
      hL] at b2
    have hLN : L + N ≤ n := by
      rw [← hL, ← hN, ← sumTo_add]
      have := sumTo_mono (f := fun c => (if freq S p c % 4 = 1 then 1 else 0) +
        (if freq S p c = 3 then 1 else 0)) (g := fun _ => 1) n fun c _ => by
          by_cases h3 : freq S p c = 3 <;> simp [h3]; split <;> omega
      rw [sumTo_const] at this; omega
    omega
  · -- two symbols occur an even number of times
    have hcongr : ∀ a b, a < n → b < n → a ≠ u → a ≠ w → b ≠ u → b ≠ w →
        freq S p a % 4 = freq S p b % 4 := fun a b ha hb hau haw hbu hbw =>
      odd_congr h hn hn6 hS hp hu ha hb (Ne.symm hau) (Ne.symm hbu) eu (oth a ha hau haw)
        (oth b hb hbu hbw)
    obtain ⟨d, hd3, hdu, hdw⟩ := lt_three_other u w
    have hd : d < n := by omega
    have hud := even_odd h hn hn6 hS hp hu hd (Ne.symm hdu) eu (oth d hd hdu hdw)
    have hwd := even_odd h hn hn6 hS hp hw hd (Ne.symm hdw) ew (oth d hd hdu hdw)
    have two := sumTo_two_eq hu hw huw
    by_cases hr : freq S p d % 4 = 1
    · -- the others occur 1 time modulo 4: too many strings
      exfalso
      have b1 : sumTo (fun c => 9 * (if c = u ∨ c = w then 0 else 1)) n ≤
          sumTo (fun c => freq S p c + 4 * (if freq S p c = 5 then 1 else 0)) n := by
        apply sumTo_mono; intro c hc
        by_cases e : c = u ∨ c = w
        · simp [e]
        · simp only [e, ite_false]
          have hcu : c ≠ u := fun h' => e (Or.inl h')
          have hcw : c ≠ w := fun h' => e (Or.inr h')
          have := hcongr c d hc hd hcu hcw hdu hdw
          have := hpriv c hc
          by_cases h5 : freq S p c = 5 <;> simp [h5] <;> omega
      have e1 : sumTo (fun c => 9 * (if c = u ∨ c = w then 0 else 1)) n + 9 * 2 = 9 * n := by
        rw [sumTo_mul, ← two, ← Nat.mul_add, ← sumTo_add]
        rw [sumTo_congr n fun j _ => (show ((if j = u ∨ j = w then 0 else 1) +
          (if j = u ∨ j = w then 1 else 0)) = 1 by split <;> rfl), sumTo_const]; omega
      rw [sumTo_add, sumTo_mul 4 (fun c => if freq S p c = 5 then 1 else 0), hsum, hM] at b1
      have : 9 * 10 ≤ 9 * n := Nat.mul_le_mul_left 9 hn10
      omega
    · -- the others occur 3 times modulo 4, the two special symbols at least twice
      have hr3 : freq S p d % 4 = 3 := by have := oth d hd hdu hdw; omega
      have hu2 : 2 ≤ freq S p u := by omega
      have hw2 : 2 ≤ freq S p w := by omega
      have b1 : sumTo (fun _ => 7) n ≤
          sumTo (fun c => freq S p c + 4 * (if freq S p c = 3 then 1 else 0) +
            5 * (if c = u ∨ c = w then 1 else 0)) n := by
        apply sumTo_mono; intro c hc
        by_cases e : c = u ∨ c = w
        · rcases e with rfl | rfl
          · simp; omega
          · simp; omega
        · simp only [e, ite_false]
          have hcu : c ≠ u := fun h' => e (Or.inl h')
          have hcw : c ≠ w := fun h' => e (Or.inr h')
          have := hcongr c d hc hd hcu hcw hdu hdw
          by_cases h3 : freq S p c = 3 <;> simp [h3] <;> omega
      rw [sumTo_const, sumTo_add, sumTo_add, sumTo_mul, sumTo_mul, hsum, hN, two] at b1
      have hN3 : 3 ≤ N := by omega
      have no7 := h10b hN3
      have b2 : sumTo (fun _ => 11) n ≤
          sumTo (fun c => freq S p c + 8 * (if freq S p c = 3 then 1 else 0) +
            9 * (if c = u ∨ c = w then 1 else 0)) n := by
        apply sumTo_mono; intro c hc
        by_cases e : c = u ∨ c = w
        · rcases e with rfl | rfl
          · simp; omega
          · simp; omega
        · simp only [e, ite_false]
          have hcu : c ≠ u := fun h' => e (Or.inl h')
          have hcw : c ≠ w := fun h' => e (Or.inr h')
          have := hcongr c d hc hd hcu hcw hdu hdw
          have := no7 c hc
          by_cases h3 : freq S p c = 3 <;> simp [h3] <;> omega
      rw [sumTo_const, sumTo_add, sumTo_add, sumTo_mul, sumTo_mul, hsum, hN, two] at b2
      omega

end lemma11

/-! ## Agreements, and sums over the places in their roles -/

theorem perm_sum {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem sumTo_eq_sum (g : Nat → Nat) : ∀ k, sumTo g k = ((List.range k).map g).sum
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, ← sumTo_eq_sum g k]
    simp [sumTo]

/-- The six places, `p`, `q1` and `ρ 0, …, ρ 3`. -/
structure Roles (p q1 : Nat) (ρ : Nat → Nat) : Prop where
  hp : p < 6
  hq1 : q1 < 6
  hpq : q1 ≠ p
  hρ : ∀ k, k < 4 → ρ k < 6 ∧ ρ k ≠ p ∧ ρ k ≠ q1
  hinj : ∀ k k', k < 4 → k' < 4 → ρ k = ρ k' → k = k'

theorem Roles.sum {p q1 : Nat} {ρ : Nat → Nat} (R : Roles p q1 ρ) (g : Nat → Nat) :
    sumTo g 6 = g p + g q1 + sumTo (fun k => g (ρ k)) 4 := by
  have h0 := R.hρ 0 (by omega); have h1 := R.hρ 1 (by omega)
  have h2 := R.hρ 2 (by omega); have h3 := R.hρ 3 (by omega)
  have i01 : ρ 0 ≠ ρ 1 := fun e => by have := R.hinj 0 1 (by omega) (by omega) e; omega
  have i02 : ρ 0 ≠ ρ 2 := fun e => by have := R.hinj 0 2 (by omega) (by omega) e; omega
  have i03 : ρ 0 ≠ ρ 3 := fun e => by have := R.hinj 0 3 (by omega) (by omega) e; omega
  have i12 : ρ 1 ≠ ρ 2 := fun e => by have := R.hinj 1 2 (by omega) (by omega) e; omega
  have i13 : ρ 1 ≠ ρ 3 := fun e => by have := R.hinj 1 3 (by omega) (by omega) e; omega
  have i23 : ρ 2 ≠ ρ 3 := fun e => by have := R.hinj 2 3 (by omega) (by omega) e; omega
  have hpq := R.hpq
  let L := [p, q1, ρ 0, ρ 1, ρ 2, ρ 3]
  have hL : L.Nodup := by
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    omega
  have hsub : ∀ x ∈ L, x ∈ List.range 6 := by
    intro x hx
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [List.mem_range]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact R.hp
    · exact R.hq1
    all_goals omega
  obtain ⟨r, hr⟩ := perm_of_subset L (List.range 6) hL hsub
  have hrl := hr.length_eq
  simp only [List.length_range, List.length_append, L, List.length_cons, List.length_nil] at hrl
  have : r = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst this
  rw [List.append_nil] at hr
  rw [sumTo_eq_sum, perm_sum (hr.map g)]
  simp [L, sumTo]
  omega

/-- The number of places where two strings agree. -/
def agr (x y : Str) : Nat := sumTo (fun j => if sym x j = sym y j then 1 else 0) 6

theorem dist_agr {x y : Str} (hx : x.length = 6) (hy : y.length = 6) : dist x y + agr x y = 6 := by
  rw [dist_sumTo x y (by rw [hx, hy]), hx, agr, ← sumTo_add]
  rw [sumTo_congr 6 fun j _ => (show ((if sym x j = sym y j then 0 else 1) +
    (if sym x j = sym y j then 1 else 0)) = 1 by split <;> rfl), sumTo_const]

theorem agr_odd {n : Nat} {S : List Str} (h : OddSet n 6 S) {x y : Str} (hx : x ∈ S) (hy : y ∈ S)
    (hne : x ≠ y) : agr x y % 2 = 1 := by
  have := dist_agr (h.1 x hx).1 (h.1 y hy).1
  have := odd_of_mem h hx hy hne
  omega

theorem agr_roles {p q1 : Nat} {ρ : Nat → Nat} (R : Roles p q1 ρ) (x y : Str) :
    agr x y = (if sym x p = sym y p then 1 else 0) + (if sym x q1 = sym y q1 then 1 else 0) +
      ((if sym x (ρ 0) = sym y (ρ 0) then 1 else 0) + (if sym x (ρ 1) = sym y (ρ 1) then 1 else 0) +
       (if sym x (ρ 2) = sym y (ρ 2) then 1 else 0) + (if sym x (ρ 3) = sym y (ρ 3) then 1 else 0)) := by
  rw [agr, R.sum]
  simp [sumTo]

end XorPower
