import Odd

/-!
# Length 4 with an odd number of symbols

This file continues `XorPower.lean` and `Odd.lean`. It proves Theorem 3 of `PROOF.md`:

* `length_four`: if `n ≥ 5` is odd, then `f(4, n) = 4n - 7`.

Call two strings of the collection at distance 1 a line, in the place where they differ.

* `four_lines`: if `n` is odd and there are lines in all four places, there are at most `4n - 7`
  strings. Each line gives a "star" vector with even blocks. It has product 0 with every string
  and product 1 with the star vectors of lines in other places. With them added, the sums of
  chosen vectors are still all different, as in `upper_all`.
* `free_dir`: if there is no line in some place but some line elsewhere, there are at most
  `3n - 2` strings. This counts symbols place by place (`lemmaA`, `line_out_slots`, `line_gain`).
* `no_lines`: if no two strings are at distance 1, there are at most 9 strings, or at most `n`.

The last two work for every `n`.

To trust `length_four` you only need to read the definitions at the top of `XorPower.lean`
(`dist`, `OddSet`, `Largest`). The file uses only core Lean, without Mathlib.
-/

namespace XorPower

/-! ## Places -/

/-- The symbol in place `p` of `x` (places are numbered from 0). -/
def sym (x : Str) (p : Nat) : Nat := x.getD p 0

/-- `f 0 + f 1 + ... + f (k-1)`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumTo f k + f k

theorem len4 {x : Str} (h : x.length = 4) : ∃ a b c d, x = [a, b, c, d] := by
  rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, x⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨a, b, c, d, rfl⟩

theorem sym_lt {n : Nat} {x : Str} (hx : ∀ a ∈ x, a < n) {p : Nat} (hp : p < x.length) :
    sym x p < n := by
  apply hx
  rw [sym, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
  exact List.getElem_mem hp

theorem dist_four {x y : Str} (hx : x.length = 4) (hy : y.length = 4) :
    dist x y = sumTo (fun p => if sym x p = sym y p then 0 else 1) 4 := by
  obtain ⟨a, b, c, d, rfl⟩ := len4 hx
  obtain ⟨a', b', c', d', rfl⟩ := len4 hy
  simp [dist, sumTo, sym]
  omega

example : sym [5, 6, 7, 8] 2 = 7 := rfl

theorem sumTo_congr {f g : Nat → Nat} : ∀ k, (∀ j, j < k → f j = g j) → sumTo f k = sumTo g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [sumTo]
    rw [sumTo_congr k (fun j hj => h j (by omega)), h k (by omega)]

theorem sumTo_add (f g : Nat → Nat) : ∀ k, sumTo (fun j => f j + g j) k = sumTo f k + sumTo g k
  | 0 => rfl
  | k + 1 => by simp only [sumTo, sumTo_add f g k]; omega

theorem sumTo_le (f : Nat → Nat) (c : Nat) : ∀ k, (∀ j, j < k → f j ≤ c) → sumTo f k ≤ k * c
  | 0, _ => by simp [sumTo]
  | k + 1, h => by
    have := sumTo_le f c k (fun j hj => h j (by omega))
    have := h k (by omega)
    simp only [sumTo, Nat.succ_mul]; omega

theorem le_sumTo (f : Nat → Nat) : ∀ k p, p < k → f p ≤ sumTo f k
  | 0, _, hp => by omega
  | k + 1, p, hp => by
    simp only [sumTo]
    by_cases e : p = k
    · subst e; omega
    · have := le_sumTo f k p (by omega); omega

/-- Two different terms are at most the sum. -/
theorem two_le_sumTo (f : Nat → Nat) : ∀ k p q, p < k → q < k → p ≠ q → f p + f q ≤ sumTo f k
  | 0, _, _, hp, _, _ => by omega
  | k + 1, p, q, hp, hq, hpq => by
    simp only [sumTo]
    by_cases ep : p = k
    · subst ep; have := le_sumTo f p q (by omega); omega
    · by_cases eq : q = k
      · subst eq; have := le_sumTo f q p (by omega); omega
      · have := two_le_sumTo f k p q (by omega) (by omega) hpq; omega

/-- A nonzero sum has a nonzero term. -/
theorem exists_of_sumTo (f : Nat → Nat) : ∀ k, sumTo f k ≠ 0 → ∃ j, j < k ∧ f j ≠ 0
  | 0, h => by simp [sumTo] at h
  | k + 1, h => by
    by_cases e : f k = 0
    · simp only [sumTo, e, Nat.add_zero] at h
      obtain ⟨j, hj, hf⟩ := exists_of_sumTo f k h
      exact ⟨j, by omega, hf⟩
    · exact ⟨k, by omega, e⟩

/-- Changing one term changes the sum by the same amount. -/
theorem sumTo_change (f g : Nat → Nat) : ∀ k p, p < k → (∀ j, j < k → j ≠ p → f j = g j) →
    sumTo f k + g p = sumTo g k + f p
  | 0, _, hp, _ => by omega
  | k + 1, p, hp, h => by
    simp only [sumTo]
    by_cases e : p = k
    · subst e
      rw [sumTo_congr p (fun j hj => h j (by omega) (by omega))]; omega
    · rw [h k (by omega) (fun h' => e h'.symm)]
      have := sumTo_change f g k p (by omega) (fun j hj hjp => h j (by omega) hjp); omega

/-- Ones where `f` is 0 and zeros where it is 1. -/
theorem sumTo_compl (f : Nat → Nat) : ∀ k, (∀ j, j < k → f j ≤ 1) →
    sumTo f k + sumTo (fun j => 1 - f j) k = k
  | 0, _ => rfl
  | k + 1, h => by
    have := sumTo_compl f k (fun j hj => h j (by omega))
    have := h k (by omega)
    simp only [sumTo]; omega

theorem sumTo_four (f : Nat → Nat) : sumTo f 4 = f 0 + f 1 + f 2 + f 3 := by
  simp [sumTo]

/-! ## Star vectors -/

/-- `n` bits, all 1 except the one at position `a`. -/
def allBut : Nat → Nat → Vec
  | 0, _ => []
  | n + 1, a => (!decide (a = n)) :: allBut n a

theorem allBut_length (n a : Nat) : (allBut n a).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allBut, ih]

theorem allBut_weight (n a : Nat) : weight (allBut n a) = if a < n then n - 1 else n := by
  induction n with
  | zero => simp [allBut, weight]
  | succ n ih =>
    simp only [allBut, weight, ih]
    by_cases e : a = n
    · subst e; simp
    · have hb : (!decide (a = n)) = true := by simp [e]
      rw [ite_eq_left hb]
      by_cases h : a < n
      · rw [ite_eq_left h, ite_eq_left (show a < n + 1 by omega)]; omega
      · rw [ite_eq_right h, ite_eq_right (show ¬ a < n + 1 by omega)]; omega

theorem common_cell_allBut (n x c a : Nat) : common (cell n x c) (allBut n a) =
    (if x ≠ c ∧ x < n ∧ x ≠ a then 1 else 0) + (if x ≠ c ∧ c < n ∧ c ≠ a then 1 else 0) := by
  induction n with
  | zero => simp [cell, allBut, common]
  | succ n ih =>
    simp only [cell, allBut, common, ih]
    have lx : (x < n + 1) ↔ (x < n ∨ x = n) := by omega
    have lc : (c < n + 1) ↔ (c < n ∨ c = n) := by omega
    by_cases hx : x = n <;> by_cases hc : c = n <;> by_cases ha : a = n
    all_goals
      simp only [hx, hc, ha, lx, lc]
      simp
    all_goals (repeat' split) <;> omega

theorem common_allBut (n a a' : Nat) : common (allBut n a) (allBut n a') +
    (if a < n then 1 else 0) + (if a' < n ∧ a' ≠ a then 1 else 0) = n := by
  induction n with
  | zero => simp [allBut, common]
  | succ n ih =>
    simp only [allBut, common]
    have la : (a < n + 1) ↔ (a < n ∨ a = n) := by omega
    have la' : (a' < n + 1) ↔ (a' < n ∨ a' = n) := by omega
    by_cases ha : a = n <;> by_cases ha' : a' = n
    all_goals
      simp only [ha, ha', la, la'] at ih ⊢
      simp at ih ⊢
    all_goals (repeat' split) <;> (repeat' split at ih) <;> omega

/-- For two strings `y, z`: in each place where they agree, the block is all 1 except at that
symbol; elsewhere the block is 0. -/
def star (n : Nat) : Str → Str → Vec
  | a :: y, c :: z => (if a = c then allBut n a else zero n) ++ star n y z
  | _, _ => []

/-- The number of places where `y` and `z` agree but `x` has another symbol. -/
def offDist : Str → Str → Str → Nat
  | a :: y, c :: z, e :: x => (if a = c ∧ e ≠ a then 1 else 0) + offDist y z x
  | _, _, _ => 0

/-- The number of places where `y = z`, `y' = z'` and `y ≠ y'`. -/
def bothDist : Str → Str → Str → Str → Nat
  | a :: y, c :: z, a' :: y', c' :: z' =>
    (if a = c ∧ a' = c' ∧ a ≠ a' then 1 else 0) + bothDist y z y' z'
  | _, _, _, _ => 0

/-- In no place do both `y, z` and `y', z'` differ. -/
def NoClash : Str → Str → Str → Str → Prop
  | a :: y, c :: z, a' :: y', c' :: z' => (a = c ∨ a' = c') ∧ NoClash y z y' z'
  | _, _, _, _ => True

theorem block_length (n a c : Nat) : (if a = c then allBut n a else zero n).length = n := by
  split
  · exact allBut_length n a
  · simp [zero]

theorem star_good (n : Nat) (hn : n % 2 = 1) : ∀ (y z : Str), y.length = z.length →
    (∀ a ∈ y, a < n) → Good n y.length (star n y z)
  | [], z, h, _ => by
    cases z with
    | nil => rfl
    | cons _ _ => simp at h
  | a :: y, [], h, _ => by simp at h
  | a :: y, c :: z, h, hy => by
    refine ⟨_, _, rfl, block_length n a c, ?_,
      star_good n hn y z (by simpa using h) (fun b hb => hy b (by simp [hb]))⟩
    have ha := hy a (by simp)
    split
    · rw [allBut_weight]; simp [ha]; omega
    · rw [weight_zero]

/-- The product of `x` (relative to `b`) with a star vector. -/
theorem common_enc_star (n : Nat) : ∀ (b x y z : Str), x.length = b.length →
    y.length = b.length → z.length = b.length → (∀ a ∈ b, a < n) → (∀ a ∈ x, a < n) →
    common (enc n b x) (star n y z) % 2 = (offDist y z x + offDist y z b) % 2
  | [], x, y, z, hx, hy, hz, _, _ => by
    have : x = [] := by simpa using hx
    have : y = [] := by simpa using hy
    have : z = [] := by simpa using hz
    subst x y z; rfl
  | _ :: _, [], _, _, hx, _, _, _, _ => by simp at hx
  | _ :: _, _ :: _, [], _, _, hy, _, _, _ => by simp at hy
  | _ :: _, _ :: _, _ :: _, [], _, _, hz, _, _ => by simp at hz
  | c :: b, e :: x, a :: y, c' :: z, hx, hy, hz, hb, hxs => by
    have hc := hb c (by simp)
    have he := hxs e (by simp)
    have ih := common_enc_star n b x y z (by simpa using hx) (by simpa using hy)
      (by simpa using hz) (fun a h => hb a (by simp [h])) (fun a h => hxs a (by simp [h]))
    simp only [enc, star, offDist]
    rw [common_append _ _ _ _ (by rw [cell_length, block_length])]
    have key : common (cell n e c) (if a = c' then allBut n a else zero n) % 2 =
        ((if a = c' ∧ e ≠ a then 1 else 0) + (if a = c' ∧ c ≠ a then 1 else 0)) % 2 := by
      split
      · rw [common_cell_allBut]
        by_cases h1 : e = c
        · subst h1; simp; split <;> omega
        · simp [h1, hc, he]
          (repeat' split) <;> omega
      · rw [common_comm, common_zero]; simp_all
    omega

/-- The product of `b` itself with a star vector. -/
theorem common_hat_star (n : Nat) : ∀ (b y z : Str), y.length = b.length →
    z.length = b.length → (∀ a ∈ b, a < n) →
    common (enc n b (List.replicate b.length n)) (star n y z) = offDist y z b
  | [], y, z, hy, hz, _ => by
    have : y = [] := by simpa using hy
    have : z = [] := by simpa using hz
    subst y z; rfl
  | _ :: _, [], _, hy, _, _ => by simp at hy
  | _ :: _, _ :: _, [], _, hz, _ => by simp at hz
  | c :: b, a :: y, c' :: z, hy, hz, hb => by
    have hc := hb c (by simp)
    have ih := common_hat_star n b y z (by simpa using hy) (by simpa using hz)
      (fun a h => hb a (by simp [h]))
    simp only [List.length_cons, List.replicate_succ, enc, star, offDist]
    rw [common_append _ _ _ _ (by rw [cell_length, block_length]), ih]
    congr 1
    split
    · rw [common_cell_allBut]; simp [hc]
      by_cases h1 : n = c
      · omega
      · simp [h1]; (repeat' split) <;> omega
    · rw [common_comm, common_zero]; simp_all

/-- The product of two star vectors. -/
theorem common_star_star (n : Nat) (hn : n % 2 = 1) : ∀ (y z y' z' : Str),
    z.length = y.length → y'.length = y.length → z'.length = y.length →
    (∀ a ∈ y, a < n) → (∀ a ∈ y', a < n) →
    common (star n y z) (star n y' z') % 2 = bothDist y z y' z' % 2
  | [], z, y', z', hz, hy', hz', _, _ => by
    have : z = [] := by simpa using hz
    have : y' = [] := by simpa using hy'
    have : z' = [] := by simpa using hz'
    subst z y' z'; rfl
  | _ :: _, [], _, _, hz, _, _, _, _ => by simp at hz
  | _ :: _, _ :: _, [], _, _, hy', _, _, _ => by simp at hy'
  | _ :: _, _ :: _, _ :: _, [], _, _, hz', _, _ => by simp at hz'
  | a :: y, c :: z, a' :: y', c' :: z', hz, hy', hz', hy, hy's => by
    have ha := hy a (by simp)
    have ha' := hy's a' (by simp)
    have ih := common_star_star n hn y z y' z' (by simpa using hz) (by simpa using hy')
      (by simpa using hz') (fun a h => hy a (by simp [h])) (fun a h => hy's a (by simp [h]))
    simp only [star, bothDist]
    rw [common_append _ _ _ _ (by rw [block_length, block_length])]
    have key : common (if a = c then allBut n a else zero n)
        (if a' = c' then allBut n a' else zero n) % 2 =
        (if a = c ∧ a' = c' ∧ a ≠ a' then 1 else 0) % 2 := by
      by_cases h1 : a = c
      · by_cases h2 : a' = c'
        · rw [ite_eq_left h1, ite_eq_left h2]
          have := common_allBut n a a'
          rw [ite_eq_left ha] at this
          by_cases h3 : a = a'
          · subst h3
            have h4 : ¬ (a < n ∧ a ≠ a) := fun h => h.2 rfl
            rw [ite_eq_right h4] at this
            have h5 : ¬ (a = c ∧ a = c' ∧ a ≠ a) := fun h => h.2.2 rfl
            rw [ite_eq_right h5]; omega
          · have h4 : a' < n ∧ a' ≠ a := ⟨ha', fun e => h3 e.symm⟩
            rw [ite_eq_left h4] at this
            rw [ite_eq_left ⟨h1, h2, h3⟩]; omega
        · rw [ite_eq_left h1, ite_eq_right h2, common_comm, common_zero]
          rw [ite_eq_right (fun h => h2 h.2.1)]
      · rw [ite_eq_right h1, common_zero, ite_eq_right (fun h => h1 h.1)]
    omega

/-! ## Lines -/

theorem pair_of_mem {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) :
    ∀ {S : List α}, S.Pairwise R → ∀ {x y}, x ∈ S → y ∈ S → x ≠ y → R x y
  | [], _, _, _, hx, _, _ => by simp at hx
  | a :: S, h, x, y, hx, hy, hne => by
    obtain ⟨ha, hS⟩ := List.pairwise_cons.1 h
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · exact absurd rfl hne
    · exact ha y hy'
    · exact hR _ _ (ha x hx')
    · exact pair_of_mem hR hS hx' hy' hne

theorem odd_of_mem {n l : Nat} {S : List Str} (h : OddSet n l S) {x y : Str} (hx : x ∈ S)
    (hy : y ∈ S) (hne : x ≠ y) : dist x y % 2 = 1 :=
  pair_of_mem (fun a b h => by rw [dist_comm]; exact h) h.2 hx hy hne

theorem nodup_of_oddSet {n l : Nat} {S : List Str} (h : OddSet n l S) : S.Nodup :=
  h.2.imp fun {a b} hab e => by subst e; rw [dist_self] at hab; omega

/-- Splitting the distances from `x` to `y` and to `z` by the places where `y, z` agree. -/
theorem split3 : ∀ (x y z : Str), y.length = x.length → z.length = x.length →
    ∃ u v, dist x y = offDist y z x + u ∧ dist x z = offDist y z x + v ∧
      u ≤ dist y z ∧ v ≤ dist y z ∧ dist y z ≤ u + v
  | [], y, z, hy, hz => by
    have : y = [] := by simpa using hy
    have : z = [] := by simpa using hz
    subst y z; exact ⟨0, 0, rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | _ :: _, [], _, hy, _ => by simp at hy
  | _ :: _, _ :: _, [], _, hz => by simp at hz
  | e :: x, a :: y, c :: z, hy, hz => by
    obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := split3 x y z (by simpa using hy) (by simpa using hz)
    refine ⟨(if a ≠ c ∧ e ≠ a then 1 else 0) + u, (if a ≠ c ∧ e ≠ c then 1 else 0) + v,
      ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [dist, offDist, h1, h2]
      (repeat' split) <;> omega

theorem offDist_swap : ∀ (y z x : Str), offDist z y x = offDist y z x
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | a :: y, c :: z, e :: x => by
    simp only [offDist, offDist_swap y z x]
    by_cases h : a = c
    · subst h; rfl
    · rw [ite_eq_right (fun h' => h h'.1.symm), ite_eq_right (fun h' => h h'.1)]

theorem bothDist_swap : ∀ (y z y' z' : Str), bothDist z y y' z' = bothDist y z y' z'
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | _ :: _, _ :: _, [], _ => rfl
  | _ :: _, _ :: _, _ :: _, [] => rfl
  | a :: y, c :: z, a' :: y', c' :: z' => by
    simp only [bothDist, bothDist_swap y z y' z']
    by_cases h : a = c
    · subst h; rfl
    · rw [ite_eq_right (fun h' => h h'.1.symm), ite_eq_right (fun h' => h h'.1)]

theorem noClash_swap : ∀ (y z y' z' : Str), NoClash y z y' z' → NoClash z y y' z'
  | [], [], _, _, _ => trivial
  | [], _ :: _, _, _, _ => trivial
  | _ :: _, [], _, _, _ => trivial
  | _ :: _, _ :: _, [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, [], _ => trivial
  | a :: y, c :: z, a' :: y', c' :: z', h => by
    obtain ⟨h1, h2⟩ := h
    exact ⟨h1.imp (fun e => e.symm) id, noClash_swap y z y' z' h2⟩

theorem off_off : ∀ (y z y' z' : Str), z.length = y.length → y'.length = y.length →
    z'.length = y.length → NoClash y z y' z' →
    offDist y z y' + offDist y' z' y = bothDist y z y' z' + dist y y'
  | [], z, y', z', hz, hy', hz', _ => by
    have : z = [] := by simpa using hz
    have : y' = [] := by simpa using hy'
    have : z' = [] := by simpa using hz'
    subst z y' z'; rfl
  | _ :: _, [], _, _, hz, _, _, _ => by simp at hz
  | _ :: _, _ :: _, [], _, _, hy', _, _ => by simp at hy'
  | _ :: _, _ :: _, _ :: _, [], _, _, hz', _ => by simp at hz'
  | a :: y, c :: z, a' :: y', c' :: z', hz, hy', hz', hc => by
    obtain ⟨h1, h2⟩ := hc
    have ih := off_off y z y' z' (by simpa using hz) (by simpa using hy') (by simpa using hz') h2
    simp only [offDist, bothDist, dist]
    rcases h1 with h1 | h1 <;> (repeat' split) <;> omega

/-- `x` is at even distance from a line `y, z`, in the places where `y, z` agree. -/
theorem offDist_even {n l : Nat} {S : List Str} (h : OddSet n l S) {x y z : Str} (hx : x ∈ S)
    (hy : y ∈ S) (hz : z ∈ S) (hyz : dist y z = 1) : offDist y z x % 2 = 0 := by
  have lx := (h.1 x hx).1
  have ly := (h.1 y hy).1
  have lz := (h.1 z hz).1
  obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := split3 x y z (by omega) (by omega)
  by_cases exy : x = y
  · subst exy; rw [dist_self] at h1; omega
  · by_cases exz : x = z
    · subst exz; rw [dist_self] at h2; omega
    · have o1 := odd_of_mem h hx hy exy
      have o2 := odd_of_mem h hx hz exz
      omega

/-- Two lines that never differ in the same place: their star vectors have product 1. -/
theorem bothDist_odd {n l : Nat} {S : List Str} (h : OddSet n l S) {y z y' z' : Str}
    (hy : y ∈ S) (hz : z ∈ S) (hy' : y' ∈ S) (hz' : z' ∈ S) (h1 : dist y z = 1)
    (h2 : dist y' z' = 1) (hc : NoClash y z y' z') : bothDist y z y' z' % 2 = 1 := by
  have ly := (h.1 y hy).1
  have lz := (h.1 z hz).1
  have ly' := (h.1 y' hy').1
  have lz' := (h.1 z' hz').1
  by_cases e : y = y'
  · subst e
    have hzy : z ≠ y := fun e' => by subst e'; rw [dist_self] at h1; omega
    have key := off_off z y y z' (by omega) (by omega) (by omega) (noClash_swap y z y z' hc)
    rw [offDist_swap, bothDist_swap] at key
    have e1 := offDist_even h hy hy hz h1
    have e2 := offDist_even h hz hy hz' h2
    have o := odd_of_mem h hz hy hzy
    omega
  · have key := off_off y z y' z' (by omega) (by omega) (by omega) hc
    have e1 := offDist_even h hy' hy hz h1
    have e2 := offDist_even h hy hy' hz' h2
    have o := odd_of_mem h hy hy' e
    omega

/-! ## Telling sums of vectors apart -/

/-- If a sum of chosen vectors always shows which were chosen, there are at most `l(n-1)`
vectors. -/
theorem decodable_le (n l : Nat) (hn : 1 ≤ n) (L : List Vec) (hg : ∀ v ∈ L, Good n l v)
    (D : Vec → List Bool) (hD : ∀ T, T.length = L.length → D (comb (l * n) L T) = T) :
    L.length ≤ l * (n - 1) := by
  obtain ⟨r, hr⟩ := perm_of_subset ((allChoices L.length).map (comb (l * n) L)) (allGood n l)
    (List.pairwise_map.2 ((nodup_allChoices L.length).imp_of_mem fun hT hT' hne e => hne (by
      rw [← hD _ (length_of_mem_allChoices _ _ hT), e, hD _ (length_of_mem_allChoices _ _ hT')])))
    (fun x hx => by
      obtain ⟨T, _, rfl⟩ := List.mem_map.1 hx
      exact mem_allGood n l _ (comb_good n l L T hg))
  have hc := hr.length_eq
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [length_allGood, List.length_append, List.length_map, length_allChoices] at hc
  have h1 : 2 ^ L.length ≤ 2 ^ (l * m) := by omega
  have h2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 h1
  simpa using h2

theorem add_zero_left : ∀ (N : Nat) (v : Vec), v.length = N → add (zero N) v = v
  | _, [], h => by subst h; rfl
  | N, a :: v, h => by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨v.length, by simp at h; omega⟩
    show add (false :: zero M) (a :: v) = a :: v
    simp only [add, Bool.false_xor, add_zero_left M v (by simp at h; omega)]

theorem add_assoc' : ∀ (u v w : Vec), add (add u v) w = add u (add v w)
  | a :: u, b :: v, c :: w => by simp only [add, Bool.xor_assoc, add_assoc' u v w]
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl

theorem comb_append (n l : Nat) : ∀ (L₁ L₂ : List Vec) (T₁ T₂ : List Bool),
    T₁.length = L₁.length → (∀ v ∈ L₁, Good n l v) → (∀ v ∈ L₂, Good n l v) →
    comb (l * n) (L₁ ++ L₂) (T₁ ++ T₂) = add (comb (l * n) L₁ T₁) (comb (l * n) L₂ T₂)
  | [], L₂, [], T₂, _, _, h₂ => by
    show comb (l * n) L₂ T₂ = add (zero (l * n)) (comb (l * n) L₂ T₂)
    rw [add_zero_left _ _ (comb_good n l L₂ T₂ h₂).length]
  | [], _, _ :: _, _, h, _, _ => by simp at h
  | _ :: _, _, [], _, h, _, _ => by simp at h
  | v :: L₁, L₂, t :: T₁, T₂, h, h₁, h₂ => by
    have ih := comb_append n l L₁ L₂ T₁ T₂ (by simpa using h)
      (fun w hw => h₁ w (by simp [hw])) h₂
    cases t with
    | true => simp only [List.cons_append, comb, ih, add_assoc']
    | false => simp only [List.cons_append, comb, ih]

/-- A sum of vectors that all have product 0 with `w` has product 0 with `w`. -/
theorem form_comb_false (n l : Nat) (w : Vec) : ∀ (L : List Vec) (T : List Bool),
    (∀ v ∈ L, Good n l v) → (∀ v ∈ L, form v w = false) → form (comb (l * n) L T) w = false
  | [], _, _, _ => form_zero _ w
  | _ :: _, [], _, _ => form_zero _ w
  | v :: L, true :: T, hg, hw => by
    have hv := hg v (by simp)
    have hL : ∀ x ∈ L, Good n l x := fun x hx => hg x (by simp [hx])
    simp only [comb]
    rw [form_add _ _ _ (by rw [hv.length, (comb_good n l L T hL).length]), hw v (by simp),
      form_comb_false n l w L T hL (fun x hx => hw x (by simp [hx]))]; rfl
  | _ :: L, false :: T, hg, hw =>
    form_comb_false n l w L T (fun x hx => hg x (by simp [hx])) (fun x hx => hw x (by simp [hx]))

/-- As `form_comb`, for vectors that need not have `quad = 1`. -/
theorem form_comb' (n l : Nat) (L : List Vec) : ∀ T, T.length = L.length →
    (∀ v ∈ L, Good n l v) → L.Pairwise (fun u v => form u v = true) →
    L.map (fun w => form (comb (l * n) L T) w) = T.map (fun t => parity T ^^ t) := by
  induction L with
  | nil =>
    intro T hT _ _
    have : T = [] := by simpa using hT
    subst this; rfl
  | cons v L ih =>
    intro T hT hg hp
    have hvL := (List.pairwise_cons.1 hp).1
    have hv := hg v (by simp)
    have hL : ∀ x ∈ L, Good n l x := fun x hx => hg x (by simp [hx])
    have hLv : ∀ x ∈ L, form x v = true := fun x hx => by rw [form_comm]; exact hvL x hx
    match T with
    | [] => simp at hT
    | t :: T =>
      have hT' : T.length = L.length := by simpa using hT
      have hrec := ih T hT' hL (List.pairwise_cons.1 hp).2
      have hout := form_comb_out n l v L T hT' hL hLv
      have key : ∀ w, form (comb (l * n) (v :: L) (t :: T)) w =
          ((t && form v w) ^^ form (comb (l * n) L T) w) := by
        intro w
        cases t with
        | true =>
          simp only [comb, Bool.true_and]
          exact form_add _ _ _ (by rw [hv.length, (comb_good n l L T hL).length])
        | false => simp [comb]
      simp only [List.map_cons, List.cons.injEq]
      constructor
      · rw [key, form_self hv, hout]
        simp only [parity]
        cases t <;> cases parity T <;> rfl
      · have h1 : L.map (fun w => form (comb (l * n) (v :: L) (t :: T)) w) =
            (L.map (fun w => form (comb (l * n) L T) w)).map (fun s => t ^^ s) := by
          rw [List.map_map]
          refine List.map_congr_left fun w hw => ?_
          simp only [Function.comp]
          rw [key, hvL w hw, Bool.and_true]
        rw [h1, hrec, List.map_map]
        refine List.map_congr_left fun s _ => ?_
        simp only [Function.comp, parity, Bool.xor_assoc]

/-- For an even number of such vectors, the sum shows which were chosen. -/
theorem decode_comb' (n l : Nat) (L : List Vec) (T : List Bool) (hT : T.length = L.length)
    (hg : ∀ v ∈ L, Good n l v) (hp : L.Pairwise (fun u v => form u v = true))
    (he : L.length % 2 = 0) : decode L (comb (l * n) L T) = T := by
  have hp' : parity (T.map fun t => parity T ^^ t) = parity T := by
    rw [parity_map]
    have : ¬ T.length % 2 = 1 := by omega
    simp [this]
  unfold decode
  rw [form_comb' n l L T hT hg hp, hp', List.map_map]
  conv => rhs; rw [← List.map_id T]
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp, id]
  cases parity T <;> cases t <;> rfl

theorem decode_congr (L : List Vec) (x x' : Vec)
    (h : L.map (fun v => form x v) = L.map (fun v => form x' v)) : decode L x = decode L x' := by
  unfold decode; rw [h]

theorem decode'_congr (L : List Vec) (w x x' : Vec)
    (h : L.map (fun v => form x v) = L.map (fun v => form x' v)) (hw : form x w = form x' w) :
    decode' L w x = decode' L w x' := by
  unfold decode'; rw [h, hw]

/-! ## Lines in all four directions -/

/-- Two strings of length 4 at distance 1 agree in every place but the one where they
differ. -/
theorem line_agree {y z : Str} (hy : y.length = 4) (hz : z.length = 4) (h1 : dist y z = 1)
    {p : Nat} (hp : p < 4) (h2 : sym y p ≠ sym z p) {j : Nat} (hj : j < 4) (hjp : j ≠ p) :
    sym y j = sym z j := by
  rw [dist_four hy hz] at h1
  have h3 := two_le_sumTo (fun p => if sym y p = sym z p then 0 else 1) 4 p j hp hj
    (fun e => hjp e.symm)
  rw [ite_eq_right h2] at h3
  by_cases e : sym y j = sym z j
  · exact e
  · rw [ite_eq_right e] at h3; omega

theorem noClash_four {y z y' z' : Str} (hy : y.length = 4) (hz : z.length = 4)
    (hy' : y'.length = 4) (hz' : z'.length = 4)
    (h : ∀ j, j < 4 → sym y j = sym z j ∨ sym y' j = sym z' j) : NoClash y z y' z' := by
  obtain ⟨a0, a1, a2, a3, rfl⟩ := len4 hy
  obtain ⟨b0, b1, b2, b3, rfl⟩ := len4 hz
  obtain ⟨c0, c1, c2, c3, rfl⟩ := len4 hy'
  obtain ⟨d0, d1, d2, d3, rfl⟩ := len4 hz'
  exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), trivial⟩

/-- **Lines in all four directions.** If `n` is odd and, for each place, two strings of the
collection differ in that place only, then the collection has at most `4n - 7` strings. -/
theorem four_lines (n : Nat) (hn : n % 2 = 1) (S : List Str) (h : OddSet n 4 S)
    (hl : ∀ p, p < 4 → ∃ y ∈ S, ∃ z ∈ S, dist y z = 1 ∧ sym y p ≠ sym z p) :
    S.length + 7 ≤ 4 * n := by
  obtain ⟨y0, hy0, z0, hz0, d0, e0⟩ := hl 0 (by omega)
  obtain ⟨y1, hy1, z1, hz1, d1, e1⟩ := hl 1 (by omega)
  obtain ⟨y2, hy2, z2, hz2, d2, e2⟩ := hl 2 (by omega)
  obtain ⟨y3, hy3, z3, hz3, d3, e3⟩ := hl 3 (by omega)
  -- the line in place `p` and the line in place `p'` never differ in the same place
  have clash : ∀ {y z y' z' : Str} {p p' : Nat}, y ∈ S → z ∈ S → y' ∈ S → z' ∈ S →
      p < 4 → p' < 4 → p ≠ p' → dist y z = 1 → sym y p ≠ sym z p → dist y' z' = 1 →
      sym y' p' ≠ sym z' p' → form (star n y z) (star n y' z') = true := by
    intro y z y' z' p p' hy hz hy' hz' hp hp' hpp' h1 h2 h1' h2'
    have ly := (h.1 y hy)
    have lz := (h.1 z hz)
    have ly' := (h.1 y' hy')
    have lz' := (h.1 z' hz')
    have hc : NoClash y z y' z' := noClash_four ly.1 lz.1 ly'.1 lz'.1 fun j hj => by
      by_cases e : j = p
      · subst e; exact Or.inr (line_agree ly'.1 lz'.1 h1' hp' h2' hj hpp')
      · exact Or.inl (line_agree ly.1 lz.1 h1 hp h2 hj e)
    have := common_star_star n hn y z y' z' (by omega) (by omega) (by omega) ly.2 ly'.2
    have := bothDist_odd h hy hz hy' hz' h1 h1' hc
    unfold form; simp; omega
  have sg : ∀ y ∈ S, ∀ z ∈ S, Good n 4 (star n y z) := by
    intro y hy z hz
    have ly := h.1 y hy
    have lz := h.1 z hz
    have := star_good n hn y z (by omega) ly.2
    rwa [ly.1] at this
  cases S with
  | nil => simp at hy0
  | cons b S' =>
    have hbS : b ∈ b :: S' := by simp
    have hb := h.1 b hbS
    have hA := anti_of_oddSet h
    let L₁ := S'.map (enc n b)
    let L₂ := [star n y0 z0, star n y1 z1, star n y2 z2, star n y3 z3]
    let w := hat n b
    have hg₁ : ∀ v ∈ L₁, Good n 4 v := fun v hv => (hA.1 v hv).1
    have hw₁ : ∀ v ∈ L₁, form v w = true := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
      have hxl := h.1 x (by simp [hx])
      have e := enc_hat n b x (by rw [hxl.1, hb.1]) hb.2 hxl.2
      have hd : dist x b % 2 = 1 := by
        rw [dist_comm]; exact (List.pairwise_cons.1 h.2).1 x hx
      unfold form; rw [e, hd]; rfl
    have hg₂ : ∀ v ∈ L₂, Good n 4 v := by
      intro v hv
      simp only [L₂, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact sg _ hy0 _ hz0
      · exact sg _ hy1 _ hz1
      · exact sg _ hy2 _ hz2
      · exact sg _ hy3 _ hz3
    have hp₂ : L₂.Pairwise (fun u v => form u v = true) := by
      have c01 := clash hy0 hz0 hy1 hz1 (p := 0) (p' := 1) (by omega) (by omega) (by omega)
        d0 e0 d1 e1
      have c02 := clash hy0 hz0 hy2 hz2 (p := 0) (p' := 2) (by omega) (by omega) (by omega)
        d0 e0 d2 e2
      have c03 := clash hy0 hz0 hy3 hz3 (p := 0) (p' := 3) (by omega) (by omega) (by omega)
        d0 e0 d3 e3
      have c12 := clash hy1 hz1 hy2 hz2 (p := 1) (p' := 2) (by omega) (by omega) (by omega)
        d1 e1 d2 e2
      have c13 := clash hy1 hz1 hy3 hz3 (p := 1) (p' := 3) (by omega) (by omega) (by omega)
        d1 e1 d3 e3
      have c23 := clash hy2 hz2 hy3 hz3 (p := 2) (p' := 3) (by omega) (by omega) (by omega)
        d2 e2 d3 e3
      refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
        (List.Pairwise.cons ?_ List.Pairwise.nil)))
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; assumption
      · intro x hx; simp at hx
    -- strings (relative to `b`) and star vectors have product 0
    have orth : ∀ u ∈ L₁, ∀ d ∈ L₂, form u d = false := by
      intro u hu d hd
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
      have hxS : x ∈ b :: S' := by simp [hx]
      have hxl := h.1 x hxS
      have key : ∀ y ∈ b :: S', ∀ z ∈ b :: S', dist y z = 1 →
          form (enc n b x) (star n y z) = false := by
        intro y hy z hz hyz
        have ly := h.1 y hy
        have lz := h.1 z hz
        have := common_enc_star n b x y z (by omega) (by omega) (by omega) hb.2 hxl.2
        have e1 := offDist_even h hxS hy hz hyz
        have e2 := offDist_even h hbS hy hz hyz
        unfold form; simp; omega
      simp only [L₂, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact key _ hy0 _ hz0 d0
      · exact key _ hy1 _ hz1 d1
      · exact key _ hy2 _ hz2 d2
      · exact key _ hy3 _ hz3 d3
    -- star vectors and `b` itself have product 0
    have orth_w : ∀ d ∈ L₂, form d w = false := by
      intro d hd
      have key : ∀ y ∈ b :: S', ∀ z ∈ b :: S', dist y z = 1 → form (star n y z) w = false := by
        intro y hy z hz hyz
        have ly := h.1 y hy
        have lz := h.1 z hz
        have := common_hat_star n b y z (by omega) (by omega) hb.2
        have e2 := offDist_even h hbS hy hz hyz
        unfold form
        rw [common_comm]
        show decide (common (enc n b (List.replicate b.length n)) (star n y z) % 2 = 1) = false
        rw [this]; simp; omega
      simp only [L₂, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact key _ hy0 _ hz0 d0
      · exact key _ hy1 _ hz1 d1
      · exact key _ hy2 _ hz2 d2
      · exact key _ hy3 _ hz3 d3
    -- the sum of chosen vectors shows which were chosen
    let D : Vec → List Bool := fun σ => decode' L₁ w σ ++ decode L₂ σ
    have hD : ∀ T, T.length = (L₁ ++ L₂).length → D (comb (4 * n) (L₁ ++ L₂) T) = T := by
      intro T hT
      rw [List.length_append] at hT
      rw [← List.take_append_drop L₁.length T]
      have ht₁ : (T.take L₁.length).length = L₁.length := by simp; omega
      have ht₂ : (T.drop L₁.length).length = L₂.length := by simp; omega
      rw [comb_append n 4 L₁ L₂ _ _ ht₁ hg₁ hg₂]
      generalize T.take L₁.length = T₁ at ht₁ ⊢
      generalize T.drop L₁.length = T₂ at ht₂ ⊢
      have l₁ := (comb_good n 4 L₁ T₁ hg₁).length
      have l₂ := (comb_good n 4 L₂ T₂ hg₂).length
      have f₂ : ∀ v ∈ L₁, form (comb (4 * n) L₂ T₂) v = false := fun v hv =>
        form_comb_false n 4 v L₂ T₂ hg₂ (fun d hd => by rw [form_comm]; exact orth v hv d hd)
      have f₂w : form (comb (4 * n) L₂ T₂) w = false := form_comb_false n 4 w L₂ T₂ hg₂ orth_w
      have f₁ : ∀ d ∈ L₂, form (comb (4 * n) L₁ T₁) d = false := fun d hd =>
        form_comb_false n 4 d L₁ T₁ hg₁ (fun u hu => orth u hu d hd)
      show decode' L₁ w _ ++ decode L₂ _ = T₁ ++ T₂
      rw [decode'_congr L₁ w _ (comb (4 * n) L₁ T₁)
          (List.map_congr_left fun v hv => by rw [form_add _ _ _ (by omega), f₂ v hv,
            Bool.xor_false])
          (by rw [form_add _ _ _ (by omega), f₂w, Bool.xor_false]),
        decode'_comb n 4 L₁ w T₁ ht₁ hA hw₁,
        decode_congr L₂ _ (comb (4 * n) L₂ T₂)
          (List.map_congr_left fun d hd => by rw [form_add _ _ _ (by omega), f₁ d hd,
            Bool.false_xor]),
        decode_comb' n 4 L₂ T₂ ht₂ hg₂ hp₂ (by simp [L₂])]
    have hle := decodable_le n 4 (by omega) (L₁ ++ L₂) (fun v hv => by
      rcases List.mem_append.1 hv with hv | hv
      · exact hg₁ v hv
      · exact hg₂ v hv) D hD
    simp only [List.length_append, L₁, L₂, List.length_map, List.length_cons,
      List.length_nil] at hle
    simp only [List.length_cons]
    omega

/-! ## Counting -/

theorem sumTo_zero (f : Nat → Nat) (k : Nat) (h : ∀ j, j < k → f j = 0) : sumTo f k = 0 := by
  have := sumTo_le f 0 k (fun j hj => by rw [h j hj]; exact Nat.le_refl 0); omega

/-- A sum with a single nonzero term. -/
theorem sumTo_single (f : Nat → Nat) : ∀ k p, p < k → (∀ j, j < k → j ≠ p → f j = 0) →
    sumTo f k = f p
  | 0, _, hp, _ => by omega
  | k + 1, p, hp, h => by
    simp only [sumTo]
    by_cases e : p = k
    · subst e; rw [sumTo_zero f p (fun j hj => h j (by omega) (by omega))]; omega
    · rw [sumTo_single f k p (by omega) (fun j hj hjp => h j (by omega) hjp),
        h k (by omega) (fun h' => e h'.symm)]; omega

/-- If every member of `L` passes exactly one of the tests `P 0, ..., P (k-1), Q`, then the
length of `L` is the sum of the numbers passing each test. -/
theorem length_partition (P : Nat → α → Bool) (Q : α → Bool) (k : Nat) : ∀ (L : List α),
    (∀ x ∈ L, sumTo (fun p => if P p x = true then 1 else 0) k +
      (if Q x = true then 1 else 0) = 1) →
    L.length = sumTo (fun p => L.countP (P p)) k + L.countP Q
  | [], _ => by simp only [List.countP_nil, List.length_nil]; rw [sumTo_zero _ k (fun _ _ => rfl)]
  | x :: L, h => by
    have ih := length_partition P Q k L (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    simp only [List.countP_cons, List.length_cons]
    rw [sumTo_add (fun p => L.countP (P p)) (fun p => if P p x = true then 1 else 0)]
    omega

/-- At most one member of `L` passes a test that no two different members pass together. -/
theorem countP_le_one {P : α → Bool} : ∀ {L : List α}, L.Nodup →
    (∀ x ∈ L, ∀ x' ∈ L, x ≠ x' → P x = true → P x' = true → False) → L.countP P ≤ 1
  | [], _, _ => by simp
  | x :: L, hn, h => by
    obtain ⟨hx, hL⟩ := List.pairwise_cons.1 hn
    rw [List.countP_cons]
    by_cases e : P x = true
    · have : L.countP P = 0 := List.countP_eq_zero.2 fun x' hx' hp =>
        h x (by simp) x' (by simp [hx']) (hx x' hx') e hp
      rw [this, ite_eq_left e]; omega
    · have := countP_le_one hL (fun y hy y' hy' => h y (by simp [hy]) y' (by simp [hy']))
      simp [e]; omega

/-! ## A direction without lines -/

/-- `x` differs from some string of `S` in place `p` only. -/
def inLine (S : List Str) (p : Nat) (x : Str) : Bool :=
  S.any fun y => decide (dist x y = 1) && decide (sym x p ≠ sym y p)

/-- No string of `S` differs from `x` in a single place. -/
def single (S : List Str) (x : Str) : Bool := S.all fun y => decide (dist x y ≠ 1)

/-- The symbols in place `p` of the strings that are not on a line in place `p`. -/
def outSlots (n : Nat) (S : List Str) (p : Nat) : List Nat :=
  (List.range n).filter fun a => S.any fun t => !inLine S p t && decide (sym t p = a)

theorem inLine_iff {S : List Str} {p : Nat} {x : Str} :
    inLine S p x = true ↔ ∃ y ∈ S, dist x y = 1 ∧ sym x p ≠ sym y p := by
  simp [inLine]

theorem single_iff {S : List Str} {x : Str} : single S x = true ↔ ∀ y ∈ S, dist x y ≠ 1 := by
  simp [single]

/-- **Lemma A.** A string outside a line in place `p` has neither of the line's symbols in
place `p`. -/
theorem lemmaA {n : Nat} {S : List Str} (h : OddSet n 4 S) {x y w : Str} (hx : x ∈ S)
    (hy : y ∈ S) (hw : w ∈ S) (hxy : dist x y = 1) {p : Nat} (hp : p < 4)
    (hp' : sym x p ≠ sym y p) (hwx : w ≠ x) (hwy : w ≠ y) : sym w p ≠ sym x p := by
  have lx := (h.1 x hx).1
  have ly := (h.1 y hy).1
  have lw := (h.1 w hw).1
  have o1 := odd_of_mem h hw hx hwx
  have o2 := odd_of_mem h hw hy hwy
  rw [dist_four lw lx] at o1
  rw [dist_four lw ly] at o2
  have key := sumTo_change (fun j => if sym w j = sym x j then 0 else 1)
    (fun j => if sym w j = sym y j then 0 else 1) 4 p hp (fun j hj hjp => by
      show (if sym w j = sym x j then 0 else 1) = (if sym w j = sym y j then 0 else 1)
      rw [line_agree lx ly hxy hp hp' hj hjp])
  intro e
  rw [ite_eq_left e, ite_eq_right (fun e' => hp' (e.symm.trans e'))] at key
  omega

/-- A string lies on lines in at most one direction. -/
theorem one_dir {n : Nat} {S : List Str} (h : OddSet n 4 S) {x : Str} (hx : x ∈ S) {p p' : Nat}
    (hp : p < 4) (hp' : p' < 4) (h1 : inLine S p x = true) (h2 : inLine S p' x = true) :
    p = p' := by
  obtain ⟨y, hy, d1, e1⟩ := inLine_iff.1 h1
  obtain ⟨y', hy', d2, e2⟩ := inLine_iff.1 h2
  by_cases e : p = p'
  · exact e
  · exfalso
    have lx := (h.1 x hx).1
    have ly' := (h.1 y' hy').1
    have hy'x : y' ≠ x := fun e' => by subst e'; rw [dist_self] at d2; omega
    have a1 : sym x p = sym y' p := line_agree lx ly' d2 hp' e2 hp e
    have hy'y : y' ≠ y := fun e' => e1 (by rw [← e']; exact a1)
    exact lemmaA h hx hy hy' d1 hp e1 hy'x hy'y a1.symm

/-- Every string is on lines in exactly one direction, or single. -/
theorem partition_one {n : Nat} {S : List Str} (h : OddSet n 4 S) {x : Str} (hx : x ∈ S) :
    sumTo (fun p => if inLine S p x = true then 1 else 0) 4 +
      (if single S x = true then 1 else 0) = 1 := by
  by_cases hs : single S x = true
  · rw [ite_eq_left hs, sumTo_zero _ 4 (fun p _ => ite_eq_right fun hl => by
      obtain ⟨y, hy, d, _⟩ := inLine_iff.1 hl
      exact single_iff.1 hs y hy d)]
  · rw [ite_eq_right hs]
    have : ∃ y ∈ S, dist x y = 1 :=
      Classical.byContradiction fun hc => hs (single_iff.2 fun y hy d => hc ⟨y, hy, d⟩)
    obtain ⟨y, hy, d⟩ := this
    have lx := (h.1 x hx).1
    have ly := (h.1 y hy).1
    obtain ⟨p, hp, hne⟩ := exists_of_sumTo (fun p => if sym x p = sym y p then 0 else 1) 4
      (by rw [← dist_four lx ly, d]; omega)
    have hsp : sym x p ≠ sym y p := fun e => hne (by rw [ite_eq_left e])
    have hin : inLine S p x = true := inLine_iff.2 ⟨y, hy, d, hsp⟩
    rw [sumTo_single _ 4 p hp (fun j hj hjp => ite_eq_right fun hl =>
      hjp (one_dir h hx hj hp hl hin)), ite_eq_left hin]

theorem single_not_partner {S : List Str} {t x : Str} (ht : single S t = true) (hx : x ∈ S) :
    dist t x ≠ 1 := single_iff.1 ht x hx

theorem single_not_inLine {S : List Str} {x : Str} (hs : single S x = true) (p : Nat) :
    inLine S p x = false := by
  cases hl : inLine S p x
  · rfl
  · obtain ⟨y, hy, d, _⟩ := inLine_iff.1 hl
    exact absurd d (single_iff.1 hs y hy)

theorem mem_outSlots {n : Nat} {S : List Str} {p : Nat} {t : Str} (ht : t ∈ S)
    (hl : inLine S p t = false) (hlt : sym t p < n) : sym t p ∈ outSlots n S p := by
  refine List.mem_filter.2 ⟨List.mem_range.2 hlt, ?_⟩
  simp only [List.any_eq_true]
  exact ⟨t, ht, by simp [hl]⟩

/-- In place `p`, the strings on lines in place `p` have their own symbols: no other string has
them there (Lemma A). So these strings and the symbols of all other strings in place `p` number
at most `n` together. -/
theorem line_out_slots {n : Nat} {S : List Str} (h : OddSet n 4 S) {p : Nat} (hp : p < 4) :
    S.countP (inLine S p) + (outSlots n S p).length ≤ n := by
  have hS := nodup_of_oddSet h
  have hU : ((S.filter (inLine S p)).map (fun x => sym x p)).Nodup := by
    refine List.pairwise_map.2 ((List.Pairwise.filter _ hS).imp_of_mem ?_)
    intro x x' hx hx' hne e
    obtain ⟨hxS, hxl⟩ := List.mem_filter.1 hx
    obtain ⟨hx'S, _⟩ := List.mem_filter.1 hx'
    obtain ⟨y, hy, d, e'⟩ := inLine_iff.1 hxl
    by_cases hx'y : x' = y
    · subst hx'y; exact e' e
    · exact lemmaA h hxS hy hx'S d hp e' (fun e'' => hne e''.symm) hx'y e.symm
  have hV : (outSlots n S p).Nodup := List.Pairwise.filter _ List.nodup_range
  have hUV : ((S.filter (inLine S p)).map (fun x => sym x p) ++ outSlots n S p).Nodup := by
    refine List.pairwise_append.2 ⟨hU, hV, ?_⟩
    intro a ha a' ha' e
    subst e
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    obtain ⟨hxS, hxl⟩ := List.mem_filter.1 hx
    obtain ⟨y, hy, d, e'⟩ := inLine_iff.1 hxl
    obtain ⟨_, ht⟩ := List.mem_filter.1 ha'
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨t, htS, htl, htp⟩ := ht
    have htl' : inLine S p t = false := by simpa using htl
    have hyl : inLine S p y = true :=
      inLine_iff.2 ⟨x, hxS, by rw [dist_comm]; exact d, fun e'' => e' e''.symm⟩
    have htx : t ≠ x := fun e'' => by subst e''; simp [hxl] at htl'
    have hty : t ≠ y := fun e'' => by subst e''; simp [hyl] at htl'
    exact lemmaA h hxS hy htS d hp e' htx hty htp
  have hsub : (S.filter (inLine S p)).map (fun x => sym x p) ++ outSlots n S p ⊆
      List.range n := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      have hxl := h.1 x (List.mem_filter.1 hx).1
      exact List.mem_range.2 (sym_lt hxl.2 (by omega))
    · exact (List.mem_filter.1 ha).1
  have := hUV.length_le_of_subset hsub
  rw [List.length_append, List.length_map, List.length_range] at this
  rw [List.countP_eq_length_filter]; exact this

/-- Two different single strings are at distance 3. -/
theorem singles_three {n : Nat} {S : List Str} (h : OddSet n 4 S) {x x' : Str} (hx : x ∈ S)
    (hx' : x' ∈ S) (hs : single S x = true) (hne : x ≠ x') : dist x x' = 3 := by
  have o := odd_of_mem h hx hx' hne
  have d1 := single_not_partner hs hx'
  have lx := (h.1 x hx).1
  have lx' := (h.1 x' hx').1
  have := sumTo_le (fun p => if sym x p = sym x' p then 0 else 1) 1 4 (fun j _ => by
    split <;> omega)
  rw [← dist_four lx lx'] at this
  omega

/-- Two different single strings agree in at most one place. -/
theorem singles_agree {n : Nat} {S : List Str} (h : OddSet n 4 S) {x x' : Str} (hx : x ∈ S)
    (hx' : x' ∈ S) (hs : single S x = true) (hne : x ≠ x') {j q : Nat} (hj : j < 4) (hq : q < 4)
    (hjq : j ≠ q) (e1 : sym x j = sym x' j) (e2 : sym x q = sym x' q) : False := by
  have d := singles_three h hx hx' hs hne
  have lx := (h.1 x hx).1
  have lx' := (h.1 x' hx').1
  rw [dist_four lx lx'] at d
  have c := sumTo_compl (fun p => if sym x p = sym x' p then 0 else 1) 4 (fun j _ => by
    split <;> omega)
  have t := two_le_sumTo (fun p => 1 - if sym x p = sym x' p then 0 else 1) 4 j q hj hq hjq
  simp only [ite_eq_left e1, ite_eq_left e2] at t
  omega

/-- If four single strings share a symbol in place `q`, all single strings do. -/
theorem singles_share {n : Nat} {S : List Str} (h : OddSet n 4 S) {q a : Nat} (hq : q < 4)
    (h4 : 4 ≤ (S.filter (single S)).countP (fun x => sym x q == a)) :
    ∀ y ∈ S, single S y = true → sym y q = a := by
  intro y hy hys
  apply Classical.byContradiction
  intro hya
  have hS := nodup_of_oddSet h
  let X := (S.filter (single S)).filter (fun x => sym x q == a)
  have hX : ∀ x ∈ X, x ∈ S ∧ single S x = true ∧ sym x q = a := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hx
    obtain ⟨hx3, hx4⟩ := List.mem_filter.1 hx1
    exact ⟨hx3, hx4, by simpa using hx2⟩
  have hXn : X.Nodup := List.Pairwise.filter _ (List.Pairwise.filter _ hS)
  have ly := (h.1 y hy).1
  -- each member of `X` agrees with `y` in exactly one place
  have hpart := length_partition (fun j x => decide (sym x j = sym y j)) (fun _ => false) 4 X
    (by
      intro x hx
      obtain ⟨hxS, hxs, hxa⟩ := hX x hx
      have hxy : x ≠ y := fun e => hya (by rw [← e]; exact hxa)
      have d := singles_three h hxS hy hxs hxy
      have lx := (h.1 x hxS).1
      rw [dist_four lx ly] at d
      have c := sumTo_compl (fun p => if sym x p = sym y p then 0 else 1) 4 (fun j _ => by
        split <;> omega)
      have e : sumTo (fun p => 1 - if sym x p = sym y p then 0 else 1) 4 =
          sumTo (fun p => if decide (sym x p = sym y p) = true then 1 else 0) 4 :=
        sumTo_congr 4 (fun j _ => by simp only [decide_eq_true_eq]; split <;> rfl)
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      omega)
  -- in place `q` none agree; elsewhere at most one does
  have hq0 : X.countP (fun x => decide (sym x q = sym y q)) = 0 :=
    List.countP_eq_zero.2 fun x hx e => hya (by
      have := (hX x hx).2.2; simp at e; rw [← e]; exact this)
  have hle : ∀ j, j < 4 → j ≠ q → X.countP (fun x => decide (sym x j = sym y j)) ≤ 1 :=
    fun j hj hjq => countP_le_one hXn fun x hx x' hx' hne e1 e2 => by
      obtain ⟨hxS, hxs, hxa⟩ := hX x hx
      obtain ⟨hx'S, _, hx'a⟩ := hX x' hx'
      simp only [decide_eq_true_eq] at e1 e2
      exact singles_agree h hxS hx'S hxs hne hj hq hjq (e1.trans e2.symm) (hxa.trans hx'a.symm)
  have hlen : X.length = (S.filter (single S)).countP (fun x => sym x q == a) := by
    rw [List.countP_eq_length_filter]
  simp only [List.countP_eq_zero.2 (fun _ _ (h : false = true) => Bool.noConfusion h),
    Nat.add_zero, sumTo_four] at hpart
  have h0 := hle 0 (by omega)
  have h1 := hle 1 (by omega)
  have h2 := hle 2 (by omega)
  have h3 := hle 3 (by omega)
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl
  · have := h1 (by omega); have := h2 (by omega); have := h3 (by omega); omega
  · have := h0 (by omega); have := h2 (by omega); have := h3 (by omega); omega
  · have := h0 (by omega); have := h1 (by omega); have := h3 (by omega); omega
  · have := h0 (by omega); have := h1 (by omega); have := h2 (by omega); omega

/-- If all single strings share their symbol in place `q`, they have different symbols in any
other place, so there are at most `n` of them. -/
theorem singles_le_n {n : Nat} {S : List Str} (h : OddSet n 4 S) {q a : Nat} (hq : q < 4)
    (hall : ∀ y ∈ S, single S y = true → sym y q = a) : S.countP (single S) ≤ n := by
  obtain ⟨p, hp, hpq⟩ : ∃ p, p < 4 ∧ p ≠ q :=
    if e : q = 0 then ⟨1, by omega, by omega⟩ else ⟨0, by omega, by omega⟩
  have hS := nodup_of_oddSet h
  have hM : ((S.filter (single S)).map (fun x => sym x p)).Nodup := by
    refine List.pairwise_map.2 ((List.Pairwise.filter _ hS).imp_of_mem ?_)
    intro x x' hx hx' hne e
    obtain ⟨hxS, hxs⟩ := List.mem_filter.1 hx
    obtain ⟨hx'S, hx's⟩ := List.mem_filter.1 hx'
    exact singles_agree h hxS hx'S hxs hne hp hq hpq e
      ((hall x hxS hxs).trans (hall x' hx'S hx's).symm)
  have hsub : (S.filter (single S)).map (fun x => sym x p) ⊆ List.range n := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    have hxl := h.1 x (List.mem_filter.1 hx).1
    exact List.mem_range.2 (sym_lt hxl.2 (by omega))
  have := hM.length_le_of_subset hsub
  rw [List.length_map, List.length_range] at this
  rw [List.countP_eq_length_filter]; exact this

theorem countP_split (A B : α → Bool) : ∀ (L : List α),
    L.countP (fun y => A y && B y) + L.countP (fun y => A y && !B y) = L.countP A
  | [] => rfl
  | y :: L => by
    have := countP_split A B L
    simp only [List.countP_cons]
    cases A y <;> cases B y <;> simp <;> omega

/-- Two different single strings agree in exactly one place. -/
theorem singles_agree_once {n : Nat} {S : List Str} (h : OddSet n 4 S) {x y : Str} (hx : x ∈ S)
    (hy : y ∈ S) (hs : single S x = true) (hne : x ≠ y) :
    sumTo (fun π => if (sym x π == sym y π) = true then 1 else 0) 4 = 1 := by
  have d := singles_three h hx hy hs hne
  rw [dist_four (h.1 x hx).1 (h.1 y hy).1] at d
  have c := sumTo_compl (fun π => if sym x π = sym y π then 0 else 1) 4 (fun j _ => by
    split <;> omega)
  have e : sumTo (fun π => 1 - if sym x π = sym y π then 0 else 1) 4 =
      sumTo (fun π => if (sym x π == sym y π) = true then 1 else 0) 4 :=
    sumTo_congr 4 (fun j _ => by by_cases e : sym x j = sym y j <;> simp [e])
  omega

/-- If no symbol in any place is shared by four single strings, there are at most 9 single
strings: the others agree with one of them in one place each, at most two per place. -/
theorem singles_le_nine {n : Nat} {S : List Str} (h : OddSet n 4 S)
    (hB : ∀ q, q < 4 → ∀ a, (S.filter (single S)).countP (fun x => sym x q == a) ≤ 3) :
    S.countP (single S) ≤ 9 := by
  rw [List.countP_eq_length_filter]
  have hTn : (S.filter (single S)).Nodup := List.Pairwise.filter _ (nodup_of_oddSet h)
  cases hT : S.filter (single S) with
  | nil => simp
  | cons x T' =>
    have hxT : x ∈ S.filter (single S) := by rw [hT]; simp
    have hxS := (List.mem_filter.1 hxT).1
    rw [← hT]
    have hpart := length_partition (fun π y => (sym y π == sym x π) && !(y == x))
      (fun y => y == x) 4 (S.filter (single S)) (by
        intro y hy
        obtain ⟨hyS, hys⟩ := List.mem_filter.1 hy
        by_cases e : y = x
        · subst e
          rw [sumTo_zero _ 4 (fun j _ => by simp)]
          simp
        · have := singles_agree_once h hyS hxS hys e
          have hne : (y == x) = false := by simpa using e
          simp only [hne, Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false,
            Nat.add_zero]
          exact this)
    have hQ : (S.filter (single S)).countP (fun y => y == x) ≤ 1 :=
      countP_le_one hTn fun y hy y' hy' hne e1 e2 => hne (by simp at e1 e2; rw [e1, e2])
    have hP : ∀ π, π < 4 →
        (S.filter (single S)).countP (fun y => (sym y π == sym x π) && !(y == x)) ≤ 2 := by
      intro π hπ
      have hs := countP_split (fun y => sym y π == sym x π) (fun y => y == x)
        (S.filter (single S))
      have hpos : 0 < (S.filter (single S)).countP (fun y => (sym y π == sym x π) && (y == x)) :=
        List.countP_pos_iff.2 ⟨x, hxT, by simp⟩
      have := hB π hπ (sym x π)
      omega
    rw [sumTo_four] at hpart
    have := hP 0 (by omega)
    have := hP 1 (by omega)
    have := hP 2 (by omega)
    have := hP 3 (by omega)
    omega

/-- **No lines at all.** If no two strings are at distance 1, there are at most 9 strings, or
at most `n`. -/
theorem no_lines {n : Nat} {S : List Str} (h : OddSet n 4 S)
    (hno : ¬ ∃ y ∈ S, ∃ z ∈ S, dist y z = 1) : S.length ≤ 9 ∨ S.length ≤ n := by
  have hall : ∀ x ∈ S, single S x = true := fun x hx =>
    single_iff.2 fun y hy d => hno ⟨x, hx, y, hy, d⟩
  have hc : S.countP (single S) = S.length := List.countP_eq_length.2 hall
  by_cases hA : ∃ q, q < 4 ∧ ∃ a, 4 ≤ (S.filter (single S)).countP (fun x => sym x q == a)
  · obtain ⟨q, hq, a, ha⟩ := hA
    have := singles_le_n h hq (singles_share h hq ha)
    omega
  · have := singles_le_nine h fun q hq a => Nat.le_of_not_lt fun hlt => hA ⟨q, hq, a, hlt⟩
    omega

/-- The two places other than `p₀` and `p`. -/
theorem other_two {p₀ p : Nat} (hp₀ : p₀ < 4) (hp : p < 4) (hne : p ≠ p₀) :
    ∃ q r, q < 4 ∧ r < 4 ∧ q ≠ p₀ ∧ r ≠ p₀ ∧ q ≠ p ∧ r ≠ p ∧ q ≠ r ∧
      ∀ f : Nat → Nat, sumTo f 4 = f p₀ + f p + f q + f r := by
  rcases (by omega : p₀ = 0 ∨ p₀ = 1 ∨ p₀ = 2 ∨ p₀ = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
  all_goals first
    | omega
    | exact ⟨0, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        fun f => by rw [sumTo_four] <;> omega⟩
    | exact ⟨0, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        fun f => by rw [sumTo_four] <;> omega⟩
    | exact ⟨0, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        fun f => by rw [sumTo_four] <;> omega⟩
    | exact ⟨1, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        fun f => by rw [sumTo_four] <;> omega⟩
    | exact ⟨1, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        fun f => by rw [sumTo_four] <;> omega⟩
    | exact ⟨2, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        fun f => by rw [sumTo_four] <;> omega⟩

/-- Single strings that agree with `y` in place `v` have different symbols in place `u`. -/
theorem gain_zero {n : Nat} {S : List Str} (h : OddSet n 4 S) {u v : Nat} (hu : u < 4)
    (hv : v < 4) (huv : u ≠ v) (y : Str) :
    (S.filter (single S)).countP (fun x => sym x v == sym y v) ≤ (outSlots n S u).length := by
  have hTn : (S.filter (single S)).Nodup := List.Pairwise.filter _ (nodup_of_oddSet h)
  have hM : (((S.filter (single S)).filter (fun x => sym x v == sym y v)).map
      (fun x => sym x u)).Nodup := by
    refine List.pairwise_map.2 ((List.Pairwise.filter _ hTn).imp_of_mem ?_)
    intro x x' hx hx' hne e
    obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hx
    obtain ⟨hx'1, hx'2⟩ := List.mem_filter.1 hx'
    obtain ⟨hxS, hxs⟩ := List.mem_filter.1 hx1
    obtain ⟨hx'S, _⟩ := List.mem_filter.1 hx'1
    simp only [beq_iff_eq] at hx2 hx'2
    exact singles_agree h hxS hx'S hxs hne hu hv huv e (hx2.trans hx'2.symm)
  have hsub : ((S.filter (single S)).filter (fun x => sym x v == sym y v)).map
      (fun x => sym x u) ⊆ outSlots n S u := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    obtain ⟨hxS, hxs⟩ := List.mem_filter.1 (List.mem_filter.1 hx).1
    have hxl := h.1 x hxS
    exact mem_outSlots hxS (single_not_inLine hxs u) (sym_lt hxl.2 (by omega))
  have := hM.length_le_of_subset hsub
  rw [List.length_map] at this
  rw [List.countP_eq_length_filter]; exact this

/-- If moreover `y` is not single and not on a line in place `u`, its own symbol in place `u` is
one more. -/
theorem gain_one {n : Nat} {S : List Str} (h : OddSet n 4 S) {u v : Nat} (hu : u < 4)
    (hv : v < 4) (huv : u ≠ v) {y : Str} (hy : y ∈ S) (hys : single S y = false)
    (hyu : inLine S u y = false) :
    (S.filter (single S)).countP (fun x => sym x v == sym y v) + 1 ≤
      (outSlots n S u).length := by
  have hTn : (S.filter (single S)).Nodup := List.Pairwise.filter _ (nodup_of_oddSet h)
  have hM : (sym y u :: ((S.filter (single S)).filter (fun x => sym x v == sym y v)).map
      (fun x => sym x u)).Nodup := by
    refine List.nodup_cons.2 ⟨?_, List.pairwise_map.2 ((List.Pairwise.filter _ hTn).imp_of_mem ?_)⟩
    · intro hm
      obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
      obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hx
      obtain ⟨hxS, hxs⟩ := List.mem_filter.1 hx1
      simp only [beq_iff_eq] at hx2
      have hxy : x ≠ y := fun e' => by subst e'; rw [hxs] at hys; exact Bool.noConfusion hys
      exact singles_agree h hxS hy hxs hxy hu hv huv e hx2
    · intro x x' hx hx' hne e
      obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hx
      obtain ⟨hx'1, hx'2⟩ := List.mem_filter.1 hx'
      obtain ⟨hxS, hxs⟩ := List.mem_filter.1 hx1
      obtain ⟨hx'S, _⟩ := List.mem_filter.1 hx'1
      simp only [beq_iff_eq] at hx2 hx'2
      exact singles_agree h hxS hx'S hxs hne hu hv huv e (hx2.trans hx'2.symm)
  have hsub : (sym y u :: ((S.filter (single S)).filter (fun x => sym x v == sym y v)).map
      (fun x => sym x u)) ⊆ outSlots n S u := by
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · have hyl := h.1 y hy
      exact mem_outSlots hy hyu (sym_lt hyl.2 (by omega))
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
      obtain ⟨hxS, hxs⟩ := List.mem_filter.1 (List.mem_filter.1 hx).1
      have hxl := h.1 x hxS
      exact mem_outSlots hxS (single_not_inLine hxs u) (sym_lt hxl.2 (by omega))
  have := hM.length_le_of_subset hsub
  rw [List.length_cons, List.length_map] at this
  rw [List.countP_eq_length_filter]; exact this

/-- **The gain from a line.** Let `y, z` differ in place `p` only, and let `q, r` be the places
other than `p₀` and `p`. Sort the single strings by the one place where they agree with `y` (never
`p`). Those agreeing in place `p₀` have different symbols in place `p`; those agreeing in place `r`
have different symbols in place `q`, all different from `y`'s; and the same with `q, r`
exchanged. So the three places have at least two more symbols outside lines than there are
single strings. -/
theorem line_gain {n : Nat} {S : List Str} (h : OddSet n 4 S) {p₀ p q r : Nat}
    (hp₀ : p₀ < 4) (hp : p < 4) (hq : q < 4) (hr : r < 4) (h1 : p ≠ p₀) (h4 : q ≠ p)
    (h5 : r ≠ p) (h6 : q ≠ r) (hsum : ∀ f : Nat → Nat, sumTo f 4 = f p₀ + f p + f q + f r)
    {y z : Str} (hy : y ∈ S) (hz : z ∈ S) (hyz : dist y z = 1) (hyzp : sym y p ≠ sym z p) :
    S.countP (single S) + 2 ≤
      (outSlots n S p).length + (outSlots n S q).length + (outSlots n S r).length := by
  have hyl : inLine S p y = true := inLine_iff.2 ⟨z, hz, hyz, hyzp⟩
  have hys : single S y = false := by
    cases e : single S y
    · rfl
    · exact absurd hyz (single_iff.1 e z hz)
  have hzl : inLine S p z = true :=
    inLine_iff.2 ⟨y, hy, by rw [dist_comm]; exact hyz, fun e => hyzp e.symm⟩
  have hyq : inLine S q y = false := by
    cases e : inLine S q y
    · rfl
    · exact absurd (one_dir h hy hp hq hyl e) (fun e' => h4 e'.symm)
  have hyr : inLine S r y = false := by
    cases e : inLine S r y
    · rfl
    · exact absurd (one_dir h hy hp hr hyl e) (fun e' => h5 e'.symm)
  -- every single string agrees with `y` in exactly one place
  have hpart := length_partition (fun π x => sym x π == sym y π) (fun _ => false) 4
    (S.filter (single S)) (by
      intro x hx
      obtain ⟨hxS, hxs⟩ := List.mem_filter.1 hx
      have hxy : x ≠ y := fun e => by subst e; rw [hxs] at hys; exact Bool.noConfusion hys
      have := singles_agree_once h hxS hy hxs hxy
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      exact this)
  rw [hsum] at hpart
  -- and never in place `p`
  have hcp : (S.filter (single S)).countP (fun x => sym x p == sym y p) = 0 :=
    List.countP_eq_zero.2 fun x hx e => by
      obtain ⟨hxS, hxs⟩ := List.mem_filter.1 hx
      have hxy : x ≠ y := fun e' => by subst e'; rw [hxs] at hys; exact Bool.noConfusion hys
      have hxz : x ≠ z := fun e' => by
        subst e'; exact absurd hzl (by rw [single_not_inLine hxs p]; decide)
      simp only [beq_iff_eq] at e
      exact lemmaA h hy hz hxS hyz hp hyzp hxy hxz e
  have hfalse : (S.filter (single S)).countP (fun _ => false) = 0 :=
    List.countP_eq_zero.2 fun _ _ e => Bool.noConfusion e
  have ga := gain_zero h hp hp₀ h1 y (n := n)
  have gb := gain_one h hq hr h6 hy hys hyq (n := n)
  have gc := gain_one h hr hq (fun e => h6 e.symm) hy hys hyr (n := n)
  rw [List.countP_eq_length_filter]
  omega

/-- **A direction without lines.** If no two strings differ in place `p₀` only, but some two
strings are at distance 1, the collection has at most `3n - 2` strings. -/
theorem free_dir (n : Nat) (S : List Str) (h : OddSet n 4 S) (p₀ : Nat) (hp₀ : p₀ < 4)
    (hfree : ¬ ∃ y ∈ S, ∃ z ∈ S, dist y z = 1 ∧ sym y p₀ ≠ sym z p₀)
    (hline : ∃ y ∈ S, ∃ z ∈ S, dist y z = 1) : S.length + 2 ≤ 3 * n := by
  obtain ⟨y, hy, z, hz, d⟩ := hline
  have ly := (h.1 y hy).1
  have lz := (h.1 z hz).1
  obtain ⟨p, hp, hne⟩ := exists_of_sumTo (fun p => if sym y p = sym z p then 0 else 1) 4
    (by rw [← dist_four ly lz, d]; omega)
  have hyzp : sym y p ≠ sym z p := fun e => hne (by rw [ite_eq_left e])
  have hpp₀ : p ≠ p₀ := fun e => hfree ⟨y, hy, z, hz, d, e ▸ hyzp⟩
  obtain ⟨q, r, hq, hr, _, _, h4, h5, h6, hsum⟩ := other_two hp₀ hp hpp₀
  have hpart := length_partition (inLine S) (single S) 4 S (fun x hx => partition_one h hx)
  rw [hsum] at hpart
  have h0 : S.countP (inLine S p₀) = 0 := List.countP_eq_zero.2 fun x hx hl => by
    obtain ⟨y', hy', d', e'⟩ := inLine_iff.1 hl
    exact hfree ⟨x, hx, y', hy', d', e'⟩
  have lp := line_out_slots h hp (n := n)
  have lq := line_out_slots h hq (n := n)
  have lr := line_out_slots h hr (n := n)
  have g := line_gain h hp₀ hp hq hr hpp₀ h4 h5 h6 hsum hy hz d hyzp (n := n)
  omega

/-! ## The result -/

/-- **Length 4.** For every odd `n ≥ 5`, the largest collection of strings of length 4 over `n`
symbols, any two at odd distance, has `4n - 7` strings. -/
theorem length_four (n : Nat) (hn : n % 2 = 1) (h5 : 5 ≤ n) : Largest n 4 (4 * n - 7) := by
  refine ⟨?_, fun S h => ?_⟩
  · obtain ⟨S, hS, hl⟩ := lower n 4 (by omega) (by decide)
    exact ⟨S, hS, by rw [hl]; simp [extra]; omega⟩
  · by_cases hall : ∀ p, p < 4 → ∃ y ∈ S, ∃ z ∈ S, dist y z = 1 ∧ sym y p ≠ sym z p
    · have := four_lines n hn S h hall; omega
    · obtain ⟨p₀, hp₀⟩ := Classical.not_forall.1 hall
      have hp₀' : p₀ < 4 := Classical.byContradiction fun hc => hp₀ fun hlt => absurd hlt hc
      have hfree : ¬ ∃ y ∈ S, ∃ z ∈ S, dist y z = 1 ∧ sym y p₀ ≠ sym z p₀ := fun he =>
        hp₀ fun _ => he
      by_cases hline : ∃ y ∈ S, ∃ z ∈ S, dist y z = 1
      · have := free_dir n S h p₀ hp₀' hfree hline; omega
      · rcases no_lines h hline with h9 | hle <;> omega

/-- For example, 5 symbols, and 15 and 21 symbols, which are not prime powers. -/
example : Largest 5 4 13 ∧ Largest 15 4 53 ∧ Largest 21 4 77 :=
  ⟨length_four 5 (by decide) (by decide), length_four 15 (by decide) (by decide),
    length_four 21 (by decide) (by decide)⟩

#print axioms length_four

end XorPower
