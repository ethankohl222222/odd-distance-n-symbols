/-!
# Strings over n symbols that always differ in an odd number of places

`f(l, n)` is the largest size of a collection of strings of length `l` over `n` symbols in which
any two strings differ in an odd number of places. (This is the clique number of the `l`-th
xor-power of the complete graph on `n` vertices.)

The results are at the very end of the file:

* `main`: if `n` is a positive multiple of 4 and `l` does not leave remainder 2 when divided
  by 4, then `f(l, n) = l(n-2) + extra l`, where `extra l` is 1, 2, 0 for `l = 0, 1, 3 (mod 4)`.
* `four_symbols`: for `n = 4` the formula holds for every `l` (OEIS A128037).
* `remainder_one`: if `l = 1, 5, 9, ...`, then `f(l, n) = l(n-2) + 2` for every even `n >= 4`.
* `remainder_two`: if `n` is a multiple of 4 and `l = 6, 10, 14, ...`, then `f(l, n)` is
  `l(n-2) - 1` or `l(n-2)`.
* `upper_even`: for every even `n`, `f(l, n) <= l(n-2) + 2`.
* `lower`: for every `n >= 3` and `l` not 2 (mod 4), `f(l, n) >= l(n-2) + extra l`.

To trust these results you only need to read the definitions in the first section (`dist`,
`OddSet`, `Largest`, `extra`). The file uses only core Lean, without Mathlib.
-/

namespace XorPower

/-! ## The statement -/

/-- A string of symbols. The symbols are the numbers `0, 1, ..., n-1`. -/
abbrev Str := List Nat

/-- The number of places where two strings differ. -/
def dist : Str → Str → Nat
  | a :: u, b :: v => (if a = b then 0 else 1) + dist u v
  | _, _ => 0

/-- `S` is a collection of strings of length `l` over the symbols `0, ..., n-1`, any two of which
differ in an odd number of places. -/
def OddSet (n l : Nat) (S : List Str) : Prop :=
  (∀ u ∈ S, u.length = l ∧ ∀ a ∈ u, a < n) ∧ S.Pairwise fun u v => dist u v % 2 = 1

/-- `m` is the size of the largest such collection. -/
def Largest (n l m : Nat) : Prop :=
  (∃ S, OddSet n l S ∧ S.length = m) ∧ ∀ S, OddSet n l S → S.length ≤ m

/-- 1, 2, 0, 0 if `l` leaves remainder 0, 1, 2, 3 when divided by 4. -/
def extra (l : Nat) : Nat := if l % 4 = 0 then 1 else if l % 4 = 1 then 2 else 0

theorem extra_mod (l r : Nat) (h : l % 4 = r % 4) : extra l = extra r := by unfold extra; rw [h]

example : dist [1, 0, 1, 2] [1, 1, 2, 0] = 3 := by decide

/-! ## Basic facts about the distance -/

theorem dist_self (u : Str) : dist u u = 0 := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [dist, ih]

theorem dist_comm (u : Str) : ∀ v, dist u v = dist v u := by
  induction u with
  | nil => intro v; cases v <;> rfl
  | cons a u ih =>
    intro v
    cases v with
    | nil => rfl
    | cons b v =>
      simp only [dist, ih v]
      by_cases h : a = b
      · simp [h]
      · have h' : b ≠ a := fun e => h e.symm
        simp [h, h']

theorem dist_append (u : Str) : ∀ u' v v' : Str, u.length = u'.length →
    dist (u ++ v) (u' ++ v') = dist u u' + dist v v' := by
  induction u with
  | nil =>
    intro u' v v' h
    cases u' with
    | nil => simp [dist]
    | cons b u' => simp at h
  | cons a u ih =>
    intro u' v v' h
    cases u' with
    | nil => simp at h
    | cons b u' =>
      have h' : u.length = u'.length := by simpa using h
      simp only [List.cons_append, dist, ih u' v v' h', Nat.add_assoc]


/-! ## Part 1: constructions -/

/-- One block of four strings of length 4, with the symbol `a + 2` on the diagonal. -/
def quad4 (a : Nat) : List Str :=
  [[a + 2, 1, 0, 1], [0, a + 2, 1, 1], [1, 0, a + 2, 1], [0, 0, 0, a + 2]]

/-- `4(n-2) + 1` strings of length 4 over `n` symbols. -/
def gadget (n : Nat) : List Str := [0, 0, 0, 0] :: (List.range (n - 2)).flatMap quad4

theorem gadget_length (n : Nat) : (gadget n).length = 4 * (n - 2) + 1 := by
  simp only [gadget, List.length_cons, List.length_flatMap, quad4, List.length_nil]
  simp [List.map_const', List.sum_replicate_nat]; omega

theorem gadget_odd (n : Nat) (hn : 3 ≤ n) : OddSet n 4 (gadget n) := by
  constructor
  · intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · simp; omega
    · obtain ⟨a, ha, hu⟩ := List.mem_flatMap.1 hu
      have ha := List.mem_range.1 ha
      simp only [quad4, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> simp <;> omega
  · refine List.pairwise_cons.2 ⟨?_, ?_⟩
    · intro u hu
      obtain ⟨a, _, hu⟩ := List.mem_flatMap.1 hu
      simp only [quad4, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> simp [dist]
    · refine List.pairwise_flatMap.2 ⟨?_, ?_⟩
      · intro a _; simp [quad4, dist]
      · refine (List.pairwise_lt_range).imp ?_
        intro a b hab u hu v hv
        have h1 : a ≠ b := by omega
        simp only [quad4, List.mem_cons, List.not_mem_nil, or_false] at hu hv
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
          simp [dist, h1]

/-- The string 1111 differs from every string of the gadget in an even number of places. -/
theorem gadget_partner (n : Nat) : ∀ u ∈ gadget n, dist u [1, 1, 1, 1] % 2 = 0 := by
  intro u hu
  rcases List.mem_cons.1 hu with rfl | hu
  · decide
  · obtain ⟨a, _, hu⟩ := List.mem_flatMap.1 hu
    simp only [quad4, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> simp [dist]

/-- From length `l` to length `l + 4`, with `4(n-2)` more strings. -/
theorem step {n l m : Nat} (hn : 3 ≤ n) (h : ∃ S, OddSet n l S ∧ S.length = m + 1) :
    ∃ S, OddSet n (l + 4) S ∧ S.length = m + 4 * (n - 2) + 1 := by
  obtain ⟨S, ⟨hS, hp⟩, hm⟩ := h
  cases S with
  | nil => simp at hm
  | cons s R =>
    obtain ⟨hsR, hR⟩ := List.pairwise_cons.1 hp
    obtain ⟨hG, hGp⟩ := gadget_odd n hn
    refine ⟨(gadget n).map (· ++ s) ++ R.map ([1, 1, 1, 1] ++ ·), ⟨?_, ?_⟩, ?_⟩
    · intro u hu
      rcases List.mem_append.1 hu with hu | hu
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hu
        have h1 := hG g hg
        have h2 := hS s (by simp)
        refine ⟨by simp [h1.1, h2.1]; omega, fun a ha => ?_⟩
        rcases List.mem_append.1 ha with ha | ha
        · exact h1.2 a ha
        · exact h2.2 a ha
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
        have h2 := hS x (by simp [hx])
        refine ⟨by simp [h2.1], fun a ha => ?_⟩
        rcases List.mem_append.1 ha with ha | ha
        · simp at ha; omega
        · exact h2.2 a ha
    · refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
      · refine List.pairwise_map.2 (hGp.imp_of_mem ?_)
        intro g g' hg hg' hodd
        rw [dist_append _ _ _ _ (by rw [(hG g hg).1, (hG g' hg').1]), dist_self]; omega
      · refine List.pairwise_map.2 (hR.imp ?_)
        intro x y hodd
        rw [dist_append _ _ _ _ rfl, dist_self]; omega
      · intro u hu v hv
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hu
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
        have h1 := gadget_partner n g hg
        have h2 := hsR x hx
        rw [dist_append _ _ _ _ (by rw [(hG g hg).1]; rfl)]; omega
    · simp only [List.length_append, List.length_map, gadget_length]
      simp only [List.length_cons] at hm
      omega

theorem base_zero (n : Nat) : ∃ S, OddSet n 0 S ∧ S.length = 0 + 1 :=
  ⟨[[]], ⟨by simp, by simp⟩, rfl⟩

theorem base_one (n : Nat) : ∃ S, OddSet n 1 S ∧ S.length = n := by
  refine ⟨(List.range n).map fun a => [a], ⟨?_, ?_⟩, by simp⟩
  · intro u hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
    simpa using ha
  · refine List.pairwise_map.2 ((List.pairwise_lt_range).imp ?_)
    intro a b hab
    have : a ≠ b := by omega
    simp [dist, this]

theorem base_three (n : Nat) (hn : 3 ≤ n) : ∃ S, OddSet n 3 S ∧ S.length = 3 * (n - 2) := by
  refine ⟨(List.range (n - 2)).flatMap fun a => [[a + 2, 0, 1], [1, a + 2, 0], [0, 1, a + 2]],
    ⟨?_, ?_⟩, ?_⟩
  · intro u hu
    obtain ⟨a, ha, hu⟩ := List.mem_flatMap.1 hu
    have ha := List.mem_range.1 ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;> simp <;> omega
  · refine List.pairwise_flatMap.2 ⟨?_, ?_⟩
    · intro a _; simp [dist]
    · refine (List.pairwise_lt_range).imp ?_
      intro a b hab u hu v hv
      have h1 : a ≠ b := by omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp [dist, h1]
  · simp only [List.length_flatMap, List.length_cons, List.length_nil]
    simp [List.map_const', List.sum_replicate_nat]; omega

/-- Six strings of length 6, with the symbol `a + 3` on the diagonal. -/
def six (a : Nat) : List Str :=
  [[a + 3, 0, 1, 2, 0, 0], [2, a + 3, 0, 1, 2, 0], [1, 2, a + 3, 2, 2, 2],
   [2, 0, 2, a + 3, 1, 2], [1, 0, 0, 0, a + 3, 1], [2, 0, 1, 2, 1, a + 3]]

def sixExtra : List Str :=
  [[0, 2, 1, 0, 2, 2], [2, 1, 0, 1, 2, 0], [0, 2, 2, 2, 2, 1], [1, 2, 2, 2, 0, 0],
   [0, 0, 2, 2, 1, 0]]

theorem base_six (n : Nat) (hn : 4 ≤ n) : ∃ S, OddSet n 6 S ∧ S.length = 6 * (n - 3) + 5 := by
  refine ⟨sixExtra ++ (List.range (n - 3)).flatMap six, ⟨?_, ?_⟩, ?_⟩
  · intro u hu
    rcases List.mem_append.1 hu with hu | hu
    · simp only [sixExtra, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
    · obtain ⟨a, ha, hu⟩ := List.mem_flatMap.1 hu
      have ha := List.mem_range.1 ha
      simp only [six, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  · refine List.pairwise_append.2 ⟨by decide, ?_, ?_⟩
    · refine List.pairwise_flatMap.2 ⟨?_, ?_⟩
      · intro a _; simp [six, dist]
      · refine (List.pairwise_lt_range).imp ?_
        intro a b hab u hu v hv
        have h1 : a ≠ b := by omega
        simp only [six, List.mem_cons, List.not_mem_nil, or_false] at hu hv
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dist, h1]
    · intro u hu v hv
      obtain ⟨a, _, hv⟩ := List.mem_flatMap.1 hv
      simp only [six, sixExtra, List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with rfl | rfl | rfl | rfl | rfl <;>
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dist]
  · simp only [List.length_append, List.length_flatMap, six, List.length_cons, List.length_nil,
      sixExtra]
    simp [List.map_const', List.sum_replicate_nat]; omega

/-- Repeating the step `q` times. -/
theorem steps {n l m : Nat} (hn : 3 ≤ n) (h : ∃ S, OddSet n l S ∧ S.length = m + 1) (q : Nat) :
    ∃ S, OddSet n (l + 4 * q) S ∧ S.length = m + q * (4 * (n - 2)) + 1 := by
  induction q with
  | zero => simpa using h
  | succ q ih =>
    obtain ⟨S, hS, hm⟩ := step hn ih
    rw [show l + 4 * (q + 1) = l + 4 * q + 4 by omega, Nat.succ_mul q]
    exact ⟨S, hS, by omega⟩

theorem lower (n l : Nat) (hn : 3 ≤ n) (hl : l % 4 ≠ 2) :
    ∃ S, OddSet n l S ∧ S.length = l * (n - 2) + extra l := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ l = r + 4 * q := ⟨l / 4, l % 4, by omega, by omega⟩
  have e : ∀ c, (c + 4 * q) * (n - 2) = c * (n - 2) + q * (4 * (n - 2)) := by
    intro c; rw [Nat.add_mul, Nat.mul_comm 4 q, Nat.mul_assoc]
  have hr' : r = 0 ∨ r = 1 ∨ r = 3 := by omega
  rcases hr' with rfl | rfl | rfl
  · obtain ⟨S, hS, hm⟩ := steps hn (base_zero n) q
    have : extra (0 + 4 * q) = 1 := extra_mod _ 0 (by omega)
    exact ⟨S, hS, by rw [hm, e, this]; omega⟩
  · have b := base_one n
    rw [show n = (n - 1) + 1 by omega] at b
    rw [show (n - 1) + 1 = n by omega] at b
    obtain ⟨S, hS, hm⟩ := steps (l := 1) (m := n - 1) hn
      (by obtain ⟨S, h1, h2⟩ := b; exact ⟨S, h1, by omega⟩) q
    have : extra (1 + 4 * q) = 2 := extra_mod _ 1 (by omega)
    exact ⟨S, hS, by rw [hm, e, this]; omega⟩
  · obtain ⟨S, hS, hm⟩ := steps (l := 3) (m := 3 * (n - 2) - 1) hn
      (by obtain ⟨S, h1, h2⟩ := base_three n hn; exact ⟨S, h1, by omega⟩) q
    have : extra (3 + 4 * q) = 0 := extra_mod _ 3 (by omega)
    exact ⟨S, hS, by rw [hm, e, this]; omega⟩

theorem lower_two (n l : Nat) (hn : 4 ≤ n) (hl : l % 4 = 2) (h6 : 6 ≤ l) :
    ∃ S, OddSet n l S ∧ S.length = l * (n - 2) - 1 := by
  obtain ⟨q, rfl⟩ : ∃ q, l = 6 + 4 * q := ⟨(l - 6) / 4, by omega⟩
  have e : (6 + 4 * q) * (n - 2) = 6 * (n - 2) + q * (4 * (n - 2)) := by
    rw [Nat.add_mul, Nat.mul_comm 4 q, Nat.mul_assoc]
  obtain ⟨S, hS, hm⟩ := steps (l := 6) (m := 6 * (n - 3) + 4) (by omega) (base_six n hn) q
  exact ⟨S, hS, by rw [hm, e]; omega⟩

/-! ## Part 2: no collection is larger

A string of length `l` becomes `l` blocks of `n` bits, with a single 1 in each block. Relative to
a fixed string `b`, every other string `x` becomes the sum of its bits and those of `b`. All
blocks of such a sum contain an even number of 1s. -/

abbrev Vec := List Bool

/-- Add two vectors, bit by bit, modulo 2. -/
def add : Vec → Vec → Vec
  | a :: u, b :: v => (a ^^ b) :: add u v
  | _, _ => []

/-- The number of common 1s. -/
def common : Vec → Vec → Nat
  | a :: u, b :: v => (if a && b then 1 else 0) + common u v
  | _, _ => 0

/-- The number of common 1s, modulo 2. -/
def form (u v : Vec) : Bool := decide (common u v % 2 = 1)

/-- The number of 1s. -/
def weight : Vec → Nat
  | a :: u => (if a then 1 else 0) + weight u
  | [] => 0

/-- Half the number of 1s, modulo 2. -/
def quad (u : Vec) : Bool := decide (weight u % 4 = 2)

def zero (N : Nat) : Vec := List.replicate N false

theorem common_comm (u : Vec) : ∀ v, common u v = common v u := by
  induction u with
  | nil => intro v; cases v <;> rfl
  | cons a u ih =>
    intro v
    cases v with
    | nil => rfl
    | cons b v => simp only [common, ih v, Bool.and_comm]

theorem common_self (u : Vec) : common u u = weight u := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [common, weight, ih]

theorem common_zero (N : Nat) : ∀ v, common (zero N) v = 0 := by
  induction N with
  | zero => intro v; rfl
  | succ N ih =>
    intro v
    cases v with
    | nil => rfl
    | cons b v =>
      have := ih v
      simp only [zero, List.replicate_succ, common] at this ⊢
      simp [this]

theorem weight_zero (N : Nat) : weight (zero N) = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [zero, List.replicate_succ, weight] at ih ⊢
    simp [ih]

theorem add_length (u : Vec) : ∀ v, u.length = v.length → (add u v).length = u.length := by
  induction u with
  | nil => intro v _; cases v <;> rfl
  | cons a u ih =>
    intro v h
    cases v with
    | nil => simp at h
    | cons b v => simp only [add, List.length_cons, ih v (by simpa using h)]

theorem common_add (u : Vec) : ∀ v w, u.length = v.length →
    common (add u v) w % 2 = (common u w + common v w) % 2 := by
  induction u with
  | nil =>
    intro v w h
    cases v with
    | nil => rfl
    | cons b v => simp at h
  | cons a u ih =>
    intro v w h
    cases v with
    | nil => simp at h
    | cons b v =>
      cases w with
      | nil => rfl
      | cons c w =>
        have := ih v w (by simpa using h)
        simp only [add, common]
        cases a <;> cases b <;> cases c <;> simp <;> omega

theorem weight_add (u : Vec) : ∀ v, u.length = v.length →
    weight (add u v) + 2 * common u v = weight u + weight v := by
  induction u with
  | nil =>
    intro v h
    cases v with
    | nil => rfl
    | cons b v => simp at h
  | cons a u ih =>
    intro v h
    cases v with
    | nil => simp at h
    | cons b v =>
      have := ih v (by simpa using h)
      simp only [add, weight, common]
      cases a <;> cases b <;> simp <;> omega

theorem form_comm (u v : Vec) : form u v = form v u := by unfold form; rw [common_comm]

theorem form_zero (N : Nat) (v : Vec) : form (zero N) v = false := by
  unfold form; rw [common_zero]; rfl

theorem form_add (u v w : Vec) (h : u.length = v.length) :
    form (add u v) w = (form u w ^^ form v w) := by
  have := common_add u v w h
  unfold form
  rcases Nat.mod_two_eq_zero_or_one (common u w) with e | e <;>
    rcases Nat.mod_two_eq_zero_or_one (common v w) with e' | e' <;>
    · have h2 : common (add u v) w % 2 = (common u w % 2 + common v w % 2) % 2 := by omega
      rw [h2, e, e']; rfl

theorem quad_zero (N : Nat) : quad (zero N) = false := by unfold quad; rw [weight_zero]; rfl

theorem quad_add (u v : Vec) (h : u.length = v.length) (hu : weight u % 2 = 0)
    (hv : weight v % 2 = 0) : quad (add u v) = ((quad u ^^ quad v) ^^ form u v) := by
  have := weight_add u v h
  unfold quad form
  rcases (by omega : weight u % 4 = 0 ∨ weight u % 4 = 2) with a | a <;>
    rcases (by omega : weight v % 4 = 0 ∨ weight v % 4 = 2) with b | b <;>
    rcases Nat.mod_two_eq_zero_or_one (common u v) with c | c <;>
    · rw [a, b, c]
      first
        | (have e : weight (add u v) % 4 = 0 := by omega); rw [e]; rfl
        | (have e : weight (add u v) % 4 = 2 := by omega); rw [e]; rfl

theorem weight_append (u v : Vec) : weight (u ++ v) = weight u + weight v := by
  induction u with
  | nil => simp [weight]
  | cons a u ih => simp only [List.cons_append, weight, ih]; omega

theorem common_append (u : Vec) : ∀ u' v v', u.length = u'.length →
    common (u ++ v) (u' ++ v') = common u u' + common v v' := by
  induction u with
  | nil =>
    intro u' v v' h
    cases u' with
    | nil => simp [common]
    | cons b u' => simp at h
  | cons a u ih =>
    intro u' v v' h
    cases u' with
    | nil => simp at h
    | cons b u' =>
      simp only [List.cons_append, common, ih u' v v' (by simpa using h), Nat.add_assoc]

theorem add_append (u : Vec) : ∀ u' v v', u.length = u'.length →
    add (u ++ v) (u' ++ v') = add u u' ++ add v v' := by
  induction u with
  | nil =>
    intro u' v v' h
    cases u' with
    | nil => simp [add]
    | cons b u' => simp at h
  | cons a u ih =>
    intro u' v v' h
    cases u' with
    | nil => simp at h
    | cons b u' => simp only [List.cons_append, add, ih u' v v' (by simpa using h)]

/-! ### Vectors whose blocks are even -/

/-- `v` consists of `l` blocks of `n` bits, each with an even number of 1s. -/
def Good (n : Nat) : Nat → Vec → Prop
  | 0, v => v = []
  | l + 1, v => ∃ c w, v = c ++ w ∧ c.length = n ∧ weight c % 2 = 0 ∧ Good n l w

theorem Good.length {n : Nat} : ∀ {l v}, Good n l v → v.length = l * n
  | 0, v, h => by simp [show v = [] from h]
  | l + 1, v, h => by
    obtain ⟨c, w, rfl, hc, _, hw⟩ := h
    rw [List.length_append, hc, hw.length, Nat.succ_mul]; omega

theorem Good.even {n : Nat} : ∀ {l v}, Good n l v → weight v % 2 = 0
  | 0, v, h => by simp [show v = [] from h, weight]
  | l + 1, v, h => by
    obtain ⟨c, w, rfl, _, he, hw⟩ := h
    have := hw.even
    rw [weight_append]; omega

theorem Good.zero (n : Nat) : ∀ l, Good n l (zero (l * n))
  | 0 => by simp [Good, XorPower.zero]
  | l + 1 => ⟨XorPower.zero n, XorPower.zero (l * n), by
      simp only [XorPower.zero, List.replicate_append_replicate]; congr 1
      rw [Nat.succ_mul]; omega, by simp [XorPower.zero], by rw [weight_zero], Good.zero n l⟩

theorem Good.add {n : Nat} : ∀ {l u v}, Good n l u → Good n l v → Good n l (add u v)
  | 0, u, v, hu, hv => by rw [show u = [] from hu, show v = [] from hv]; rfl
  | l + 1, u, v, hu, hv => by
    obtain ⟨c, w, rfl, hc, he, hw⟩ := hu
    obtain ⟨c', w', rfl, hc', he', hw'⟩ := hv
    have hl : c.length = c'.length := by omega
    have := weight_add c c' hl
    exact ⟨XorPower.add c c', XorPower.add w w', add_append _ _ _ _ hl,
      by rw [add_length _ _ hl, hc], by omega, hw.add hw'⟩

/-- The vector whose `j`-th block is constant, with value the `j`-th entry of `a`. -/
def blocks (n : Nat) : List Bool → Vec
  | [] => []
  | a :: as => List.replicate n a ++ blocks n as

theorem weight_replicate (n : Nat) (a : Bool) :
    weight (List.replicate n a) = if a then n else 0 := by
  induction n with
  | zero => cases a <;> rfl
  | succ n ih => simp only [List.replicate_succ, weight, ih]; cases a <;> simp <;> omega

theorem common_replicate (c : Vec) (a : Bool) :
    common c (List.replicate c.length a) = if a then weight c else 0 := by
  induction c with
  | nil => cases a <;> rfl
  | cons b c ih =>
    simp only [List.length_cons, List.replicate_succ, common, weight, ih]
    cases a <;> cases b <;> simp

theorem blocks_length (n : Nat) (a : List Bool) : (blocks n a).length = a.length * n := by
  induction a with
  | nil => simp [blocks]
  | cons b a ih =>
    simp only [blocks, List.length_append, List.length_replicate, ih, List.length_cons,
      Nat.succ_mul]; omega

theorem blocks_good (n : Nat) (hn : n % 2 = 0) : ∀ a, Good n a.length (blocks n a)
  | [] => rfl
  | b :: a => ⟨List.replicate n b, blocks n a, rfl, by simp, by
      rw [weight_replicate]; cases b <;> simp [hn], blocks_good n hn a⟩

theorem blocks_quad (n : Nat) (hn : n % 4 = 0) (a : List Bool) : weight (blocks n a) % 4 = 0 := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    simp only [blocks, weight_append, weight_replicate]
    cases b <;> simp <;> omega

theorem form_blocks {n : Nat} : ∀ {l v} (a : List Bool), Good n l v → a.length = l →
    form v (blocks n a) = false := by
  have key : ∀ {l v} (a : List Bool), Good n l v → a.length = l →
      common v (blocks n a) % 2 = 0 := by
    intro l
    induction l with
    | zero => intro v a h _; rw [show v = [] from h]; rfl
    | succ l ih =>
      intro v a h ha
      obtain ⟨c, w, rfl, hc, he, hw⟩ := h
      cases a with
      | nil => simp at ha
      | cons b a =>
        have h1 := ih a hw (by simpa using ha)
        have h2 := common_replicate c b
        rw [hc] at h2
        simp only [blocks]
        rw [common_append _ _ _ _ (by simp [hc]), h2]
        cases b <;> simp <;> omega
  intro l v a h ha
  unfold form; rw [key a h ha]; rfl

theorem blocks_inj (n : Nat) (hn : 0 < n) : ∀ a b : List Bool, a.length = b.length →
    blocks n a = blocks n b → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, h, e => by
    simp only [blocks] at e
    obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
    have : x = y := by
      cases n with
      | zero => omega
      | succ n => simp only [List.replicate_succ, List.cons.injEq] at e1; exact e1.1
    rw [this, blocks_inj n hn a b (by simpa using h) e2]

theorem add_cancel (u : Vec) : ∀ v w, u.length = v.length → u.length = w.length →
    add u v = add u w → v = w := by
  induction u with
  | nil =>
    intro v w h h' _
    have a : v = [] := by simpa using h.symm
    have b : w = [] := by simpa using h'.symm
    rw [a, b]
  | cons a u ih =>
    intro v w h h' e
    cases v with
    | nil => simp at h
    | cons b v =>
      cases w with
      | nil => simp at h'
      | cons c w =>
        simp only [add, List.cons.injEq] at e
        have h1 := ih v w (by simpa using h) (by simpa using h') e.2
        have h2 : b = c := by
          have := e.1; revert this; cases a <;> cases b <;> cases c <;> simp
        rw [h1, h2]

/-! ### Strings as vectors -/

/-- `n` bits: the 1 at position `a` plus the 1 at position `b`. -/
def cell : Nat → Nat → Nat → Vec
  | 0, _, _ => []
  | n + 1, a, b => (decide (a = n) ^^ decide (b = n)) :: cell n a b

theorem cell_length (n a b : Nat) : (cell n a b).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cell, ih]

theorem cell_weight (n a b : Nat) : weight (cell n a b) =
    if a = b then 0 else (if a < n then 1 else 0) + (if b < n then 1 else 0) := by
  induction n with
  | zero => simp [cell, weight]
  | succ n ih =>
    simp only [cell, weight, ih]
    by_cases h : a = b
    · simp [h]
    · by_cases h1 : a = n
      · have : b ≠ n := by omega
        have h3 : (b < n + 1) = (b < n) := by simp; omega
        simp [h1, this, h3]; split <;> omega
      · by_cases h2 : b = n
        · have h3 : (a < n + 1) = (a < n) := by simp; omega
          have h4 : ¬ a = n := h1
          simp [h2, h4, h3]; split <;> omega
        · have h3 : (a < n + 1) = (a < n) := by simp; omega
          have h4 : (b < n + 1) = (b < n) := by simp; omega
          simp [h, h1, h2, h3, h4]

theorem cell_common (n a b c : Nat) : common (cell n a b) (cell n c b) % 2 =
    ((if a = c ∧ a < n then 1 else 0) + (if a = b ∧ a < n then 1 else 0) +
      (if c = b ∧ c < n then 1 else 0) + (if b < n then 1 else 0)) % 2 := by
  induction n with
  | zero => simp [cell, common]
  | succ n ih =>
    simp only [cell, common]
    rw [Nat.add_mod, ih]
    have la : (a < n + 1) ↔ (a < n ∨ a = n) := by omega
    have lb : (b < n + 1) ↔ (b < n ∨ b = n) := by omega
    have lc : (c < n + 1) ↔ (c < n ∨ c = n) := by omega
    by_cases ha : a = n <;> by_cases hb : b = n <;> by_cases hc : c = n
    all_goals
      simp only [ha, hb, hc, la, lb, lc]
      simp
    all_goals (repeat' split) <;> omega

/-- The string `x`, relative to `b`. -/
def enc (n : Nat) : Str → Str → Vec
  | b :: bs, x :: xs => cell n x b ++ enc n bs xs
  | _, _ => []

theorem enc_weight (n : Nat) (b : Str) : ∀ x : Str, (∀ a ∈ b, a < n) → (∀ a ∈ x, a < n) →
    weight (enc n b x) = 2 * dist x b := by
  induction b with
  | nil => intro x _ _; cases x <;> rfl
  | cons c b ih =>
    intro x hb hx
    cases x with
    | nil => rfl
    | cons a x =>
      have h1 := hb c (by simp)
      have h2 := hx a (by simp)
      simp only [enc, weight_append, cell_weight, dist,
        ih x (fun a h => hb a (by simp [h])) (fun a h => hx a (by simp [h]))]
      by_cases h : a = c <;> simp [h, h1, h2] <;> omega

theorem enc_good (n : Nat) (b : Str) : ∀ x : Str, x.length = b.length → (∀ a ∈ b, a < n) →
    (∀ a ∈ x, a < n) → Good n b.length (enc n b x) := by
  induction b with
  | nil => intro x _ _ _; cases x <;> rfl
  | cons c b ih =>
    intro x hl hb hx
    cases x with
    | nil => simp at hl
    | cons a x =>
      have h1 := hb c (by simp)
      have h2 := hx a (by simp)
      refine ⟨cell n a c, enc n b x, rfl, cell_length _ _ _, ?_,
        ih x (by simpa using hl) (fun a h => hb a (by simp [h])) (fun a h => hx a (by simp [h]))⟩
      rw [cell_weight]; by_cases h : a = c <;> simp [h, h1, h2]

theorem enc_common (n : Nat) (b : Str) : ∀ x y : Str, x.length = b.length →
    y.length = b.length → (∀ a ∈ b, a < n) → (∀ a ∈ x, a < n) → (∀ a ∈ y, a < n) →
    common (enc n b x) (enc n b y) % 2 = (dist x y + dist x b + dist y b) % 2 := by
  induction b with
  | nil =>
    intro x y h h' _ _ _
    have h1 : x = [] := by simpa using h
    have h2 : y = [] := by simpa using h'
    rw [h1, h2]; rfl
  | cons c b ih =>
    intro x y h h' hb hx hy
    cases x with
    | nil => simp at h
    | cons p x =>
      cases y with
      | nil => simp at h'
      | cons q y =>
        have hc := hb c (by simp)
        have hp := hx p (by simp)
        have hq := hy q (by simp)
        have h1 := cell_common n p c q
        have h2 := ih x y (by simpa using h) (by simpa using h') (fun a h => hb a (by simp [h]))
          (fun a h => hx a (by simp [h])) (fun a h => hy a (by simp [h]))
        simp only [enc, dist]
        rw [common_append _ _ _ _ (by rw [cell_length, cell_length])]
        simp only [hc, hp, hq, and_true, ite_true] at h1
        have h3 : common (cell n p c) (cell n q c) % 2 = ((if p = q then 0 else 1) +
            (if p = c then 0 else 1) + (if q = c then 0 else 1)) % 2 := by
          rw [h1]; (repeat' split) <;> omega
        generalize (if p = q then 0 else 1) = i1 at *
        generalize (if p = c then 0 else 1) = i2 at *
        generalize (if q = c then 0 else 1) = i3 at *
        omega

/-! ### Adding up a subset of the vectors

A subset of `L` is given by a list `T` of yes/no choices, one for each vector of `L`. -/

/-- The sum of the chosen vectors. -/
def comb (N : Nat) : List Vec → List Bool → Vec
  | v :: L, true :: T => add v (comb N L T)
  | _ :: L, false :: T => comb N L T
  | _, _ => zero N

/-- The number of chosen vectors, modulo 2. -/
def parity : List Bool → Bool
  | [] => false
  | t :: T => t ^^ parity T

/-- Good vectors with `quad = 1`, any two of which have an odd number of common 1s. -/
def Anti (n l : Nat) (L : List Vec) : Prop :=
  (∀ v ∈ L, Good n l v ∧ quad v = true) ∧ L.Pairwise fun u v => form u v = true

theorem Anti.tail {n l : Nat} {v : Vec} {L : List Vec} (h : Anti n l (v :: L)) : Anti n l L :=
  ⟨fun w hw => h.1 w (by simp [hw]), (List.pairwise_cons.1 h.2).2⟩

theorem comb_good (n l : Nat) (L : List Vec) : ∀ T, (∀ v ∈ L, Good n l v) →
    Good n l (comb (l * n) L T) := by
  induction L with
  | nil => intro T _; exact Good.zero n l
  | cons v L ih =>
    intro T h
    have hv := h v (by simp)
    have hL : ∀ w ∈ L, Good n l w := fun w hw => h w (by simp [hw])
    match T with
    | [] => exact Good.zero n l
    | true :: T => exact hv.add (ih T hL)
    | false :: T => exact ih T hL

/-- If `w` has product 1 with every vector of `L`, its product with a sum of vectors of `L`
tells how many were added, modulo 2. -/
theorem form_comb_out (n l : Nat) (w : Vec) (L : List Vec) : ∀ T, T.length = L.length →
    (∀ v ∈ L, Good n l v) → (∀ v ∈ L, form v w = true) →
    form (comb (l * n) L T) w = parity T := by
  induction L with
  | nil =>
    intro T hT _ _
    have : T = [] := by simpa using hT
    subst this; exact form_zero _ w
  | cons v L ih =>
    intro T hT h hw
    have hv := h v (by simp)
    have hL : ∀ x ∈ L, Good n l x := fun x hx => h x (by simp [hx])
    have hwL : ∀ x ∈ L, form x w = true := fun x hx => hw x (by simp [hx])
    match T with
    | [] => simp at hT
    | true :: T =>
      simp only [comb, parity]
      rw [form_add _ _ _ (by rw [hv.length, (comb_good n l L T hL).length]), hw v (by simp),
        ih T (by simpa using hT) hL hwL]
    | false :: T =>
      simp only [comb, parity, Bool.false_xor]
      exact ih T (by simpa using hT) hL hwL

theorem form_self {n l : Nat} {v : Vec} (h : Good n l v) : form v v = false := by
  unfold form; rw [common_self, h.even]; rfl

/-- The products of a sum with all the vectors of `L` show which vectors were added. -/
theorem form_comb (n l : Nat) (L : List Vec) : ∀ T, T.length = L.length → Anti n l L →
    L.map (fun w => form (comb (l * n) L T) w) = T.map (fun t => parity T ^^ t) := by
  induction L with
  | nil =>
    intro T hT _
    have : T = [] := by simpa using hT
    subst this; rfl
  | cons v L ih =>
    intro T hT h
    have hvL := (List.pairwise_cons.1 h.2).1
    have hv := (h.1 v (by simp)).1
    have hL : ∀ x ∈ L, Good n l x := fun x hx => (h.1 x (by simp [hx])).1
    have hLv : ∀ x ∈ L, form x v = true := fun x hx => by rw [form_comm]; exact hvL x hx
    match T with
    | [] => simp at hT
    | t :: T =>
      have hT' : T.length = L.length := by simpa using hT
      have hrec := ih T hT' h.tail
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

theorem parity_map (c : Bool) (T : List Bool) :
    parity (T.map fun t => c ^^ t) = ((c && decide (T.length % 2 = 1)) ^^ parity T) := by
  induction T with
  | nil => simp [parity]
  | cons t T ih =>
    simp only [List.map_cons, parity, ih, List.length_cons]
    rcases Nat.mod_two_eq_zero_or_one T.length with e | e
    · have : (T.length + 1) % 2 = 1 := by omega
      simp only [e, this]
      cases c <;> cases t <;> cases parity T <;> rfl
    · have : (T.length + 1) % 2 = 0 := by omega
      simp only [e, this]
      cases c <;> cases t <;> cases parity T <;> rfl

/-- Recover the chosen subset from the sum. -/
def decode (L : List Vec) (x : Vec) : List Bool :=
  (L.map (fun w => form x w)).map fun s => parity (L.map (fun w => form x w)) ^^ s

/-- The sum of a subset of the vectors and some constant blocks. -/
def point (n l : Nat) (L : List Vec) (T a : List Bool) : Vec :=
  add (comb (l * n) L T) (blocks n a)

theorem form_point {n l : Nat} {L : List Vec} {T a : List Bool} (h : ∀ v ∈ L, Good n l v)
    (ha : a.length = l) {w : Vec} (hw : w ∈ L) :
    form (point n l L T a) w = form (comb (l * n) L T) w := by
  unfold point
  rw [form_add _ _ _ (by rw [(comb_good n l L T h).length, blocks_length, ha]),
    form_comm (blocks n a) w, form_blocks a (h w hw) ha, Bool.xor_false]

/-- For an even number of vectors, the sum determines the chosen subset. -/
theorem decode_point (n l : Nat) (L : List Vec) (T a : List Bool) (hT : T.length = L.length)
    (ha : a.length = l) (h : Anti n l L) (he : L.length % 2 = 0) :
    decode L (point n l L T a) = T := by
  have hp : parity (T.map fun t => parity T ^^ t) = parity T := by
    rw [parity_map]
    have : ¬ T.length % 2 = 1 := by omega
    simp [this]
  have e : L.map (fun w => form (point n l L T a) w) = T.map (fun t => parity T ^^ t) := by
    rw [← form_comb n l L T hT h]
    exact List.map_congr_left fun w hw => form_point (fun v hv => (h.1 v hv).1) ha hw
  unfold decode
  rw [e, hp, List.map_map]
  conv => rhs; rw [← List.map_id T]
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp, id]
  cases parity T <;> cases t <;> rfl

/-! ### Listing all subsets and all good vectors -/

def allChoices : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allChoices k).map (false :: ·) ++ (allChoices k).map (true :: ·)

/-- All vectors of `n` bits with an even / odd number of 1s. -/
def bits : Nat → Bool → List Vec
  | 0, false => [[]]
  | 0, true => []
  | n + 1, p => (bits n p).map (false :: ·) ++ (bits n (!p)).map (true :: ·)

/-- All good vectors. -/
def allGood (n : Nat) : Nat → List Vec
  | 0 => [[]]
  | l + 1 => (bits n false).flatMap fun c => (allGood n l).map (c ++ ·)

theorem length_allChoices (k : Nat) : (allChoices k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [allChoices, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

theorem length_bits (n : Nat) : ∀ p, (bits (n + 1) p).length = 2 ^ n := by
  induction n with
  | zero => intro p; cases p <;> rfl
  | succ n ih =>
    intro p
    rw [bits, List.length_append, List.length_map, List.length_map, ih, ih, Nat.pow_succ]; omega

theorem length_flatMap_const (f : α → List β) (k : Nat) (L : List α)
    (h : ∀ x ∈ L, (f x).length = k) : (L.flatMap f).length = L.length * k := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.flatMap_cons, List.length_append, h x (by simp),
      ih fun y hy => h y (by simp [hy]), List.length_cons, Nat.succ_mul]; omega

theorem length_allGood (n l : Nat) : (allGood (n + 1) l).length = 2 ^ (l * n) := by
  induction l with
  | zero => simp [allGood]
  | succ l ih =>
    rw [allGood, length_flatMap_const _ (2 ^ (l * n)) _ (by intro c _; simp [ih]), length_bits,
      ← Nat.pow_add, Nat.succ_mul]
    congr 1; omega

theorem mem_bits (c : Vec) : ∀ p, (weight c % 2 = if p then 1 else 0) → c ∈ bits c.length p := by
  induction c with
  | nil => intro p h; cases p <;> simp [weight] at h; simp [bits]
  | cons a c ih =>
    intro p h
    simp only [List.length_cons, bits, List.mem_append, List.mem_map, weight] at h ⊢
    cases a with
    | false => exact Or.inl ⟨c, ih p (by simpa using h), rfl⟩
    | true =>
      refine Or.inr ⟨c, ih (!p) ?_, rfl⟩
      cases p <;> simp at h ⊢ <;> omega

theorem mem_allGood (n : Nat) : ∀ l v, Good n l v → v ∈ allGood n l
  | 0, v, h => by simp [allGood, show v = [] from h]
  | l + 1, v, h => by
    obtain ⟨c, w, rfl, hc, he, hw⟩ := h
    refine List.mem_flatMap.2 ⟨c, ?_, List.mem_map.2 ⟨w, mem_allGood n l w hw, rfl⟩⟩
    have := mem_bits c false (by simpa using he)
    rwa [hc] at this

theorem length_of_mem_allChoices (k : Nat) : ∀ T ∈ allChoices k, T.length = k := by
  induction k with
  | zero => intro T h; simp [allChoices] at h; simp [h]
  | succ k ih =>
    intro T h
    rcases List.mem_append.1 h with h | h <;>
    · obtain ⟨T', hT', rfl⟩ := List.mem_map.1 h
      simp [ih T' hT']

theorem nodup_allChoices (k : Nat) : (allChoices k).Nodup := by
  induction k with
  | zero => simp [allChoices]
  | succ k ih =>
    refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.2 (ih.imp fun h e => h (by simpa using e))
    · exact List.pairwise_map.2 (ih.imp fun h e => h (by simpa using e))
    · intro x hx y hy e
      obtain ⟨x', _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨y', _, rfl⟩ := List.mem_map.1 hy
      simp at e

/-- A list without repetitions whose members all occur in `l₂` is part of `l₂`. -/
theorem perm_of_subset [BEq α] [LawfulBEq α] (l₁ : List α) : ∀ l₂ : List α, l₁.Nodup →
    (∀ x ∈ l₁, x ∈ l₂) → ∃ r, l₂.Perm (l₁ ++ r) := by
  induction l₁ with
  | nil => intro l₂ _ _; exact ⟨l₂, .refl _⟩
  | cons a l₁ ih =>
    intro l₂ hn hs
    obtain ⟨ha, hn'⟩ := List.pairwise_cons.1 hn
    have ha₂ : a ∈ l₂ := hs a (by simp)
    obtain ⟨r, hr⟩ := ih (l₂.erase a) hn' fun x hx =>
      (List.mem_erase_of_ne (fun e => ha x hx e.symm)).2 (hs x (by simp [hx]))
    exact ⟨r, (List.perm_cons_erase ha₂).trans (.cons a hr)⟩

/-- All sums of a subset of `L` and some constant blocks. -/
def points (n l : Nat) (L : List Vec) : List Vec :=
  (allChoices L.length).flatMap fun T => (allChoices l).map fun a => point n l L T a

theorem length_points (n l : Nat) (L : List Vec) : (points n l L).length = 2 ^ (L.length + l) := by
  rw [points, length_flatMap_const _ (2 ^ l) _ (by intro T _; simp [length_allChoices]),
    length_allChoices, Nat.pow_add]

/-- For an even number of vectors in `L`, all these sums are different, so together they are part
of the list of all good vectors. -/
theorem points_in_allGood (n l : Nat) (hn : n % 2 = 0) (hn0 : 0 < n) (L : List Vec)
    (h : Anti n l L) (he : L.length % 2 = 0) :
    ∃ r, (allGood n l).Perm (points n l L ++ r) := by
  have hg : ∀ v ∈ L, Good n l v := fun v hv => (h.1 v hv).1
  refine perm_of_subset _ _ ?_ ?_
  · refine List.pairwise_flatMap.2 ⟨?_, ?_⟩
    · intro T hT
      refine List.pairwise_map.2 ((nodup_allChoices l).imp_of_mem ?_)
      intro a b ha hb hne e
      have ha := length_of_mem_allChoices _ a ha
      have hb := length_of_mem_allChoices _ b hb
      have hc := (comb_good n l L T hg).length
      exact hne (blocks_inj n hn0 a b (by omega) (add_cancel _ _ _
        (by rw [hc, blocks_length, ha]) (by rw [hc, blocks_length, hb]) e))
    · refine (nodup_allChoices L.length).imp_of_mem ?_
      intro T T' hT hT' hne x hx y hy e
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
      apply hne
      rw [← decode_point n l L T a (length_of_mem_allChoices _ T hT)
          (length_of_mem_allChoices _ a ha) h he, e,
        decode_point n l L T' b (length_of_mem_allChoices _ T' hT')
          (length_of_mem_allChoices _ b hb) h he]
  · intro x hx
    obtain ⟨T, _, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have hb := blocks_good n hn a
    rw [length_of_mem_allChoices _ a ha] at hb
    exact mem_allGood n l _ ((comb_good n l L T hg).add hb)

/-! ### Counting with signs -/

def sign (b : Bool) : Int := if b then -1 else 1

def total (f : α → Int) : List α → Int
  | [] => 0
  | x :: l => f x + total f l

theorem total_append (f : α → Int) (l₁ l₂ : List α) :
    total f (l₁ ++ l₂) = total f l₁ + total f l₂ := by
  induction l₁ with
  | nil => simp [total]
  | cons x l₁ ih => simp only [List.cons_append, total, ih]; omega

theorem total_map (f : β → Int) (g : α → β) (l : List α) :
    total f (l.map g) = total (fun x => f (g x)) l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, total, ih]

theorem total_congr {f g : α → Int} (l : List α) (h : ∀ x ∈ l, f x = g x) :
    total f l = total g l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [total]
    rw [h x (by simp), ih fun y hy => h y (by simp [hy])]

theorem total_mul (c : Int) (f : α → Int) (l : List α) :
    total (fun x => c * f x) l = c * total f l := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp only [total, ih, Int.mul_add]

theorem total_perm (f : α → Int) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    total f l₁ = total f l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [total, ih]
  | swap x y l => simp only [total]; omega
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

theorem total_flatMap (f : β → Int) (g : α → List β) (l : List α) :
    total f (l.flatMap g) = total (fun x => total f (g x)) l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, total_append, ih]; rfl

theorem total_const (c : Int) (l : List α) : total (fun _ => c) l = l.length * c := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp only [total, ih, List.length_cons]; rw [Int.natCast_succ, Int.add_mul]; omega

/-- `i ^ weight`, real part for even weight, imaginary part for odd weight. -/
def isign (v : Vec) : Int := if weight v % 4 ≤ 1 then 1 else -1

theorem isign_even (v : Vec) (h : weight v % 2 = 0) : isign v = sign (quad v) := by
  unfold isign sign quad
  rcases (by omega : weight v % 4 = 0 ∨ weight v % 4 = 2) with e | e <;> rw [e] <;> rfl

theorem weight_mem_bits (n : Nat) : ∀ p, ∀ c ∈ bits n p, weight c % 2 = if p then 1 else 0 := by
  induction n with
  | zero => intro p c h; cases p <;> simp [bits] at h; simp [h, weight]
  | succ n ih =>
    intro p c h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      simpa [weight] using ih p d hd
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      have := ih (!p) d hd
      simp only [weight]; cases p <;> simp at this ⊢ <;> omega

/-- The signed counts of one block follow the powers of `1 + i`. -/
def power : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => ((power n).1 - (power n).2, (power n).2 + (power n).1)

theorem total_bits (n : Nat) :
    total isign (bits n false) = (power n).1 ∧ total isign (bits n true) = (power n).2 := by
  induction n with
  | zero => simp [bits, total, power, isign, weight]
  | succ n ih =>
    have hf : ∀ v : Vec, isign (false :: v) = isign v := by intro v; simp [isign, weight]
    have he : ∀ v ∈ bits n false, isign (true :: v) = isign v := by
      intro v hv
      have := weight_mem_bits n false v hv
      simp only [isign, weight, ite_true]; simp at this
      split <;> split <;> omega
    have ho : ∀ v ∈ bits n true, isign (true :: v) = -1 * isign v := by
      intro v hv
      have := weight_mem_bits n true v hv
      simp only [isign, weight, ite_true]; simp at this
      split <;> split <;> omega
    simp only [bits, total_append, total_map, hf, Bool.not_false, Bool.not_true, power]
    rw [total_congr _ he, total_congr _ ho, total_mul, ih.1, ih.2]
    constructor <;> omega

theorem power_four (k : Nat) : power (4 * k) = ((-4) ^ k, 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by omega]
    simp only [power, ih, Int.pow_succ]
    ext <;> simp <;> omega

theorem good_of_mem (n : Nat) : ∀ l, ∀ v ∈ allGood n l, weight v % 2 = 0
  | 0, v, h => by simp [allGood] at h; simp [h, weight]
  | l + 1, v, h => by
    obtain ⟨c, hc, h⟩ := List.mem_flatMap.1 h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
    have h1 := weight_mem_bits n false c hc
    have h2 := good_of_mem n l w hw
    simp at h1
    rw [weight_append]; omega

/-- First count: block by block. -/
theorem total_allGood (n l : Nat) : total isign (allGood n l) = (power n).1 ^ l := by
  induction l with
  | zero => simp [allGood, total, isign, weight]
  | succ l ih =>
    rw [allGood, total_flatMap]
    have : ∀ c ∈ bits n false, total isign ((allGood n l).map (c ++ ·)) =
        (power n).1 ^ l * isign c := by
      intro c hc
      have h1 := weight_mem_bits n false c hc
      simp at h1
      rw [total_map, ← ih, Int.mul_comm, ← total_mul]
      refine total_congr _ fun w hw => ?_
      have h2 := good_of_mem n l w hw
      simp only [isign, weight_append]
      repeat' split
      all_goals omega
    rw [total_congr _ this, total_mul, (total_bits n).1, Int.pow_succ]

/-- The signed counts over the subsets of `k` vectors (`s` is the sign of a single vector).
The second number carries one more sign, for the number of chosen vectors. -/
def counts (s : Int) : Nat → Int × Int
  | 0 => (1, 1)
  | k + 1 => ((counts s k).1 + s * (counts s k).2, (counts s k).2 - s * (counts s k).1)

/-- Second count: subset by subset. -/
theorem total_comb (n l : Nat) (L : List Vec) : Anti n l L →
    total (fun T => sign (quad (comb (l * n) L T))) (allChoices L.length) =
        (counts (sign true) L.length).1 ∧
      total (fun T => sign (quad (comb (l * n) L T) ^^ parity T)) (allChoices L.length) =
        (counts (sign true) L.length).2 := by
  induction L with
  | nil =>
    intro _
    simp [allChoices, total, comb, quad_zero, parity, counts, sign]
  | cons v L ih =>
    intro h
    have hvL := (List.pairwise_cons.1 h.2).1
    have hv := h.1 v (by simp)
    have hL : ∀ x ∈ L, Good n l x := fun x hx => (h.1 x (by simp [hx])).1
    have hLv : ∀ x ∈ L, form x v = true := fun x hx => by rw [form_comm]; exact hvL x hx
    obtain ⟨ih1, ih2⟩ := ih h.tail
    have key : ∀ T ∈ allChoices L.length,
        quad (add v (comb (l * n) L T)) = ((true ^^ quad (comb (l * n) L T)) ^^ parity T) := by
      intro T hT
      have hg := comb_good n l L T hL
      rw [quad_add _ _ (by rw [hv.1.length, hg.length]) hv.1.even hg.even, hv.2, form_comm,
        form_comb_out n l v L T (length_of_mem_allChoices _ T hT) hL hLv]
    simp only [List.length_cons, allChoices, total_append, total_map, comb, counts, parity,
      Bool.false_xor, ih1, ih2]
    constructor
    · congr 1
      rw [← ih2, ← total_mul]
      refine total_congr _ fun T hT => ?_
      rw [key T hT]
      cases quad (comb (l * n) L T) <;> cases parity T <;> rfl
    · rw [Int.sub_eq_add_neg]
      congr 1
      rw [← ih1, ← Int.neg_mul, ← total_mul]
      refine total_congr _ fun T hT => ?_
      rw [key T hT]
      cases quad (comb (l * n) L T) <;> cases parity T <;> rfl

theorem counts_add_four (c : Bool) (k : Nat) :
    counts (sign c) (k + 4) = (-4 * (counts (sign c) k).1, -4 * (counts (sign c) k).2) := by
  cases c <;> simp only [counts, sign] <;> ext <;> simp <;> omega

theorem counts_add_two (c : Bool) (k : Nat) :
    (counts (sign c) (k + 2)).1 = 2 * sign c * (counts (sign c) k).2 := by
  cases c <;> simp [counts, sign] <;> omega

theorem counts_mul_four (c : Bool) (m : Nat) :
    counts (sign c) (4 * m) = ((-4) ^ m, (-4) ^ m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, counts_add_four, ih, Int.pow_succ, Int.mul_comm]

theorem quad_point {n l : Nat} (hn : n % 4 = 0) {L : List Vec} (h : ∀ v ∈ L, Good n l v)
    (T a : List Bool) (ha : a.length = l) :
    quad (point n l L T a) = quad (comb (l * n) L T) := by
  have hg := comb_good n l L T h
  have hb := blocks_quad n hn a
  have : quad (blocks n a) = false := by unfold quad; rw [hb]; rfl
  unfold point
  rw [quad_add _ _ (by rw [hg.length, blocks_length, ha]) hg.even (by omega), this,
    form_blocks a hg ha]
  simp

theorem total_points (n l : Nat) (hn : n % 4 = 0) (L : List Vec) (h : Anti n l L) :
    total isign (points n l L) = 2 ^ l * (counts (sign true) L.length).1 := by
  have hg : ∀ v ∈ L, Good n l v := fun v hv => (h.1 v hv).1
  rw [points, total_flatMap, ← (total_comb n l L h).1, ← total_mul]
  refine total_congr _ fun T _ => ?_
  rw [total_map]
  have : ∀ a ∈ allChoices l, isign (point n l L T a) = sign (quad (comb (l * n) L T)) := by
    intro a ha
    have ha := length_of_mem_allChoices _ a ha
    have hb := blocks_good n (by omega) a
    rw [ha] at hb
    rw [isign_even (point n l L T a) ((comb_good n l L T hg).add hb).even, quad_point hn hg T a ha]
  rw [total_congr _ this, total_const, length_allChoices]
  simp

/-! ### From a collection of strings to vectors -/

theorem anti_of_oddSet {n l : Nat} {b : Str} {S : List Str} (h : OddSet n l (b :: S)) :
    Anti n l (S.map (enc n b)) := by
  obtain ⟨hall, hp⟩ := h
  obtain ⟨hb, hS⟩ := List.pairwise_cons.1 hp
  have hbl := hall b (by simp)
  have hx : ∀ x ∈ S, x.length = l ∧ (∀ a ∈ x, a < n) ∧ dist x b % 2 = 1 := by
    intro x hx
    have h1 := hall x (by simp [hx])
    exact ⟨h1.1, h1.2, by rw [dist_comm]; exact hb x hx⟩
  constructor
  · intro v hv
    obtain ⟨x, hxS, rfl⟩ := List.mem_map.1 hv
    obtain ⟨h1, h2, h3⟩ := hx x hxS
    constructor
    · have := enc_good n b x (by omega) hbl.2 h2
      rwa [hbl.1] at this
    · unfold quad; rw [enc_weight n b x hbl.2 h2]; simp; omega
  · refine List.pairwise_map.2 (hS.imp_of_mem ?_)
    intro x y hxS hyS hxy
    obtain ⟨h1, h2, h3⟩ := hx x hxS
    obtain ⟨h1', h2', h3'⟩ := hx y hyS
    have := enc_common n b x y (by omega) (by omega) hbl.2 h2 h2'
    unfold form; simp; omega

theorem Anti.take {n l : Nat} {L : List Vec} (h : Anti n l L) (k : Nat) : Anti n l (L.take k) :=
  ⟨fun v hv => h.1 v (List.mem_of_mem_take hv), h.2.sublist (List.take_sublist k L)⟩

/-- An even number of such vectors is at most `l(n-2)`. -/
theorem anti_even (n l : Nat) (hn : n % 2 = 0) (hn0 : 2 ≤ n) (L : List Vec) (h : Anti n l L)
    (he : L.length % 2 = 0) : L.length ≤ l * (n - 2) := by
  obtain ⟨r, hr⟩ := points_in_allGood n l hn (by omega) L h he
  have hc := hr.length_eq
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [length_allGood, List.length_append, length_points] at hc
  have h1 : 2 ^ (L.length + l) ≤ 2 ^ (l * m) := by omega
  have h2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 h1
  have h3 : l * m = l * (m + 1 - 2) + l := by
    rw [← Nat.mul_succ]; congr 1; omega
  omega

theorem even_mul (l n : Nat) (hn : n % 2 = 0) : l * (n - 2) % 2 = 0 := by
  rw [Nat.mul_mod, show (n - 2) % 2 = 0 by omega]; simp

theorem anti_bound (n l : Nat) (hn : n % 2 = 0) (hn0 : 2 ≤ n) (L : List Vec) (h : Anti n l L) :
    L.length ≤ l * (n - 2) + 1 := by
  apply Nat.le_of_not_lt
  intro hlt
  have hl : (L.take (l * (n - 2) + 2)).length = l * (n - 2) + 2 := by simp; omega
  have h1 := even_mul l n hn
  have := anti_even n l hn hn0 _ (h.take (l * (n - 2) + 2)) (by rw [hl]; omega)
  omega

/-- With `l(n-2)` vectors, the sums run through all good vectors. -/
theorem points_all (n l : Nat) (hn : n % 2 = 0) (hn0 : 2 ≤ n) (L : List Vec) (h : Anti n l L)
    (hL : L.length = l * (n - 2)) : (allGood n l).Perm (points n l L) := by
  have he := even_mul l n hn
  obtain ⟨r, hr⟩ := points_in_allGood n l hn (by omega) L h (by omega)
  have hc := hr.length_eq
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [length_allGood, List.length_append, length_points, hL] at hc
  have h3 : l * m = l * (m + 1 - 2) + l := by
    rw [← Nat.mul_succ]; congr 1; omega
  rw [h3] at hc
  have : r = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [this, List.append_nil] at hr
  exact hr

/-- If `n` is a multiple of 4, there are `l(n-2)` such vectors only for `l = 0, 1 (mod 4)`. -/
theorem anti_sign (k l : Nat) (L : List Vec) (h : Anti (4 * (k + 1)) l L)
    (hL : L.length = l * (4 * (k + 1) - 2)) : l % 4 = 0 ∨ l % 4 = 1 := by
  have ht := total_perm isign (points_all _ l (by omega) (by omega) L h hL)
  rw [total_allGood, total_points _ l (by omega) L h, power_four, hL] at ht
  simp only at ht
  apply Decidable.byContradiction
  intro hno
  have hne : ∀ j : Nat, ((-4 : Int)) ^ j ≠ 0 := fun j => Int.pow_ne_zero (by decide)
  obtain ⟨e, he⟩ : ∃ e, l = 4 * e + 2 ∨ l = 4 * e + 3 := ⟨l / 4, by omega⟩
  have sq : ∀ j : Nat, ((-4 : Int)) ^ (2 * j) = 16 ^ j := by intro j; rw [Int.pow_mul]; rfl
  have two : ∀ j : Nat, (2 : Int) ^ (4 * j) = 16 ^ j := by intro j; rw [Int.pow_mul]; rfl
  have p16 : ∀ j : Nat, (0 : Int) < 16 ^ j := fun j => Int.pow_pos (by decide)
  rcases he with rfl | rfl
  · have e1 : (4 * e + 2) * (4 * (k + 1) - 2) = 4 * ((4 * e + 2) * k + (2 * e + 1)) := by
      rw [show 4 * (k + 1) - 2 = 4 * k + 2 by omega, Nat.mul_add, Nat.mul_left_comm]; omega
    have e2 : (k + 1) * (4 * e + 2) = ((4 * e + 2) * k + (2 * e + 1)) + (2 * e + 1) := by
      rw [Nat.succ_mul, Nat.mul_comm k]; omega
    rw [e1, counts_mul_four, ← Int.pow_mul, e2] at ht
    simp only at ht
    rw [Int.pow_add (-4) ((4 * e + 2) * k + (2 * e + 1)) (2 * e + 1),
      Int.mul_comm ((2 : Int) ^ (4 * e + 2))] at ht
    have := Int.eq_of_mul_eq_mul_left (hne _) ht
    rw [Int.pow_succ, sq, Int.pow_add, two] at this
    have := p16 e; omega
  · have e1 : (4 * e + 3) * (4 * (k + 1) - 2) = 4 * ((4 * e + 3) * k + (2 * e + 1)) + 2 := by
      rw [show 4 * (k + 1) - 2 = 4 * k + 2 by omega, Nat.mul_add, Nat.mul_left_comm]; omega
    have e2 : (k + 1) * (4 * e + 3) = ((4 * e + 3) * k + (2 * e + 1)) + (2 * e + 2) := by
      rw [Nat.succ_mul, Nat.mul_comm k]; omega
    rw [e1, counts_add_two, counts_mul_four, ← Int.pow_mul, e2] at ht
    simp only at ht
    rw [Int.pow_add (-4) ((4 * e + 3) * k + (2 * e + 1)) (2 * e + 2), ← Int.mul_assoc,
      Int.mul_comm ((2 : Int) ^ (4 * e + 3) * (2 * sign true))] at ht
    have := Int.eq_of_mul_eq_mul_left (hne _) ht
    rw [show 2 * e + 2 = 2 * (e + 1) by omega, sq, Int.pow_succ, Int.pow_add 2 (4 * e) 3, two] at this
    have := p16 e
    simp only [sign, ite_true] at *
    omega

theorem parity_eq (T : List Bool) : parity T = decide (T.count true % 2 = 1) := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    simp only [parity, ih]
    cases t with
    | false => simp
    | true =>
      simp only [List.count_cons_self]
      rcases Nat.mod_two_eq_zero_or_one (T.count true) with e | e
      · have : (T.count true + 1) % 2 = 1 := by omega
        simp [e, this]
      · have : (T.count true + 1) % 2 = 0 := by omega
        simp [e, this]

/-- The sign of a sum depends only on how many vectors were added. -/
theorem quad_comb (n l : Nat) (L : List Vec) : ∀ T, T.length = L.length → Anti n l L →
    quad (comb (l * n) L T) = decide (T.count true % 4 = 1 ∨ T.count true % 4 = 2) := by
  induction L with
  | nil =>
    intro T hT _
    have : T = [] := by simpa using hT
    subst this; exact quad_zero _
  | cons v L ih =>
    intro T hT h
    have hvL := (List.pairwise_cons.1 h.2).1
    have hv := h.1 v (by simp)
    have hL : ∀ x ∈ L, Good n l x := fun x hx => (h.1 x (by simp [hx])).1
    have hLv : ∀ x ∈ L, form x v = true := fun x hx => by rw [form_comm]; exact hvL x hx
    match T with
    | [] => simp at hT
    | false :: T =>
      have := ih T (by simpa using hT) h.tail
      simpa [comb] using this
    | true :: T =>
      have hT' : T.length = L.length := by simpa using hT
      have hrec := ih T hT' h.tail
      have hg := comb_good n l L T hL
      simp only [comb, List.count_cons_self]
      rw [quad_add _ _ (by rw [hv.1.length, hg.length]) hv.1.even hg.even, hv.2, form_comm,
        form_comb_out n l v L T hT' hL hLv, hrec, parity_eq]
      generalize T.count true = m at *
      rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with e | e | e | e
      · have h1 : m % 2 = 0 := by omega
        have h2 : (m + 1) % 4 = 1 := by omega
        simp [e, h1, h2]
      · have h1 : m % 2 = 1 := by omega
        have h2 : (m + 1) % 4 = 2 := by omega
        simp [e, h1, h2]
      · have h1 : m % 2 = 0 := by omega
        have h2 : (m + 1) % 4 = 3 := by omega
        simp [e, h1, h2]
      · have h1 : m % 2 = 1 := by omega
        have h2 : (m + 1) % 4 = 0 := by omega
        simp [e, h1, h2]

/-- If `l = 0 (mod 4)`, there are never `l(n-2) + 1` such vectors. -/
theorem anti_zero (n l : Nat) (hn : n % 4 = 0) (hn0 : 2 ≤ n) (hl : l % 4 = 0) (L : List Vec)
    (h : Anti n l L) : L.length ≤ l * (n - 2) := by
  apply Nat.le_of_not_lt
  intro hlt
  cases L with
  | nil => simp at hlt
  | cons d L =>
    have hK : (L.take (l * (n - 2))).length = l * (n - 2) := by
      simp only [List.length_cons] at hlt; simp; omega
    have hA := h.tail.take (l * (n - 2))
    have hg : ∀ v ∈ L.take (l * (n - 2)), Good n l v := fun v hv => (hA.1 v hv).1
    have hd := h.1 d (by simp)
    have hdL : ∀ w ∈ L.take (l * (n - 2)), form d w = true := fun w hw =>
      (List.pairwise_cons.1 h.2).1 w (List.mem_of_mem_take hw)
    have hm := (points_all n l (by omega) hn0 _ hA hK).mem_iff.1 (mem_allGood n l d hd.1)
    obtain ⟨T, hT, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨a, ha, hda⟩ := List.mem_map.1 hm
    have hT := length_of_mem_allChoices _ T hT
    have ha := length_of_mem_allChoices _ a ha
    -- all choices in `T` are the same
    have hcol := form_comb n l _ T hT hA
    have hall : ∀ t ∈ T, (parity T ^^ t) = true := by
      intro t ht
      have : (parity T ^^ t) ∈ T.map (fun t => parity T ^^ t) := List.mem_map.2 ⟨t, ht, rfl⟩
      rw [← hcol] at this
      obtain ⟨w, hw, hwe⟩ := List.mem_map.1 this
      rw [← hwe, ← form_point (T := T) hg ha hw, hda]
      exact hdL w hw
    have hTr : T = List.replicate T.length (!parity T) :=
      List.eq_replicate_iff.2 ⟨rfl, fun t ht => by
        have := hall t ht; revert this; cases parity T <;> cases t <;> simp⟩
    have hq := quad_comb n l _ T hT hA
    rw [← quad_point hn hg T a ha, hda, hd.2, hTr, List.count_replicate] at hq
    have hK4 : T.length % 4 = 0 := by rw [hT, hK, Nat.mul_mod, hl]; simp
    revert hq
    split
    · simp [hK4]
    · simp

/-! ### The bounds for collections of strings -/

/-- For every even `n`, no collection has more than `l(n-2) + 2` strings. -/
theorem upper_even (n l : Nat) (hn : n % 2 = 0) (hn0 : 2 ≤ n) (S : List Str)
    (h : OddSet n l S) : S.length ≤ l * (n - 2) + 2 := by
  cases S with
  | nil => simp
  | cons b S =>
    have := anti_bound n l hn hn0 _ (anti_of_oddSet h)
    simp only [List.length_map] at this
    simp only [List.length_cons]; omega

/-- If `n` is a multiple of 4, no collection has more than `l(n-2) + extra l` strings. -/
theorem upper (k l : Nat) (hk : 1 ≤ k) (S : List Str) (h : OddSet (4 * k) l S) :
    S.length ≤ l * (4 * k - 2) + extra l := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  cases S with
  | nil => simp
  | cons b S =>
    have hA := anti_of_oddSet h
    unfold extra
    split
    · have := anti_zero _ l (by omega) (by omega) (by assumption) _ hA
      simp only [List.length_map] at this
      simp only [List.length_cons]; omega
    · split
      · exact upper_even _ l (by omega) (by omega) _ h
      · apply Nat.le_of_not_lt
        intro hlt
        simp only [List.length_cons] at hlt
        have := anti_sign k l _ (hA.take (l * (4 * (k + 1) - 2))) (by simp; omega)
        omega

/-! ## The results -/

/-- **Main theorem.** Let `n = 4k` be a positive multiple of 4 and let `l` not leave remainder 2
when divided by 4. Then the largest collection of strings of length `l` over `n` symbols, any two
of which differ in an odd number of places, has exactly `l(n-2) + extra l` strings. -/
theorem main (k l : Nat) (hk : 1 ≤ k) (hl : l % 4 ≠ 2) :
    Largest (4 * k) l (l * (4 * k - 2) + extra l) :=
  ⟨lower _ l (by omega) hl, upper k l hk⟩

/-- For `l = 1, 5, 9, ...` the formula holds for every even `n ≥ 4`. -/
theorem remainder_one (n l : Nat) (hn : n % 2 = 0) (h4 : 4 ≤ n) (hl : l % 4 = 1) :
    Largest n l (l * (n - 2) + 2) := by
  have h := lower n l (by omega) (by omega)
  rw [show extra l = 2 from extra_mod _ 1 (by omega)] at h
  exact ⟨h, upper_even n l hn (by omega)⟩

/-- For `l = 6, 10, 14, ...` the maximum is `l(n-2) - 1` or `l(n-2)`. -/
theorem remainder_two (k l : Nat) (hk : 1 ≤ k) (hl : l % 4 = 2) (h6 : 6 ≤ l) :
    (∃ S, OddSet (4 * k) l S ∧ S.length = l * (4 * k - 2) - 1) ∧
      ∀ S, OddSet (4 * k) l S → S.length ≤ l * (4 * k - 2) := by
  refine ⟨lower_two _ l (by omega) hl h6, fun S h => ?_⟩
  have := upper k l hk S h
  have e : extra l = 0 := extra_mod _ 2 (by omega)
  omega

/-- With four symbols the formula holds for every length: OEIS A128037. -/
theorem four_symbols (l : Nat) : Largest 4 l (2 * l + extra l) := by
  by_cases hl : l % 4 = 2
  · constructor
    · obtain ⟨q, rfl⟩ : ∃ q, l = 2 + 4 * q := ⟨l / 4, by omega⟩
      have b : ∃ S, OddSet 4 2 S ∧ S.length = 3 + 1 :=
        ⟨[[0, 0], [0, 1], [0, 2], [0, 3]], ⟨by simp, by decide⟩, rfl⟩
      obtain ⟨S, hS, hm⟩ := steps (by decide) b q
      have e : extra (2 + 4 * q) = 0 := extra_mod _ 2 (by omega)
      exact ⟨S, hS, by omega⟩
    · intro S h
      have := upper 1 l (by decide) S h
      omega
  · have := main 1 l (by decide) hl
    rw [show l * (4 * 1 - 2) = 2 * l by omega] at this
    exact this

/-- The first values for four symbols, as listed in OEIS A128037. -/
example : [1, 2, 3, 4, 5, 6, 7].map (fun l => 2 * l + extra l) = [4, 4, 6, 9, 12, 12, 14] := by
  decide

end XorPower
