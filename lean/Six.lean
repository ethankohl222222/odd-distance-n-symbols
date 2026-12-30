import Even

/-!
# Length 6

This file proves Theorem 6 of `PROOF.md` (Section 11): for `n ≡ 2 (mod 4)` with `n ≥ 10`, no odd
collection of length 6 has `6(n-2)` strings, so `f(6, n) = 6(n-2) - 1`.

This first part is the linear algebra of Section 11.1 (Lemma 8). A string becomes a vector with a
single 1 in each of its six blocks (`sv`). `U` is the set of vectors whose six blocks all have the
same parity, and `H` the set of those vectors of `U` that are orthogonal to all the strings. Every
vector of `U` is a sum of strings plus a vector of `H`, in exactly one way, so `H` has `2^7` members.
Counting with signs then shows that the only members of `H` with `quad = false` are the 32 sums of
an even number of all-ones blocks (`key`).
-/

set_option linter.unusedSimpArgs false

namespace XorPower

/-! ## Strings as vectors -/

/-- The vector of a string: block `p` has a single 1, at the symbol in place `p`. -/
def sv (n : Nat) : Str → Vec
  | [] => []
  | a :: x => cell n a n ++ sv n x

theorem cell_one_weight (n a : Nat) : weight (cell n a n) = if a < n then 1 else 0 := by
  rw [cell_weight]
  by_cases h : a = n
  · simp [h]
  · simp [h]

theorem cell_one_common (N a c : Nat) : ∀ n, N ≥ n →
    common (cell n a N) (cell n c N) = if a = c ∧ a < n then 1 else 0 := by
  intro n
  induction n with
  | zero => intro _; simp [cell, common]
  | succ n ih =>
    intro hN
    simp only [cell, common]
    rw [ih (by omega)]
    have hN' : decide (N = n) = false := by simp; omega
    rw [hN', Bool.xor_false, Bool.xor_false]
    by_cases ha : a = n <;> by_cases hc : c = n <;> simp [ha, hc] <;> (repeat' split) <;> omega

theorem sv_length (n : Nat) : ∀ x : Str, (sv n x).length = x.length * n
  | [] => by simp [sv]
  | a :: x => by simp [sv, cell_length, sv_length n x, Nat.succ_mul]; omega

theorem sv_weight (n : Nat) : ∀ x : Str, (∀ a ∈ x, a < n) → weight (sv n x) = x.length
  | [] => fun _ => rfl
  | a :: x => fun h => by
    simp only [sv, weight_append, cell_one_weight, h a (by simp), ite_true,
      sv_weight n x (fun b hb => h b (by simp [hb])), List.length_cons]
    omega

/-- The number of common 1s of two string vectors is the number of places where they agree. -/
theorem sv_common (n : Nat) : ∀ x y : Str, x.length = y.length → (∀ a ∈ x, a < n) →
    common (sv n x) (sv n y) + dist x y = x.length
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: x, c :: y, h, hx => by
    simp only [sv, dist, List.length_cons]
    rw [common_append _ _ _ _ (by rw [cell_length, cell_length]),
      cell_one_common n a c n (Nat.le_refl n)]
    have ih := sv_common n x y (by simpa using h) (fun b hb => hx b (by simp [hb]))
    have ha := hx a (by simp)
    split <;> split <;> omega

/-! ## Sums of vectors of even weight

The same facts as for `Anti` lists in `XorPower.lean`, for vectors that have even weight but whose
blocks need not be even (string vectors of even length are like this). -/

/-- `v` has `N` entries and an even number of 1s. -/
def EvW (N : Nat) (v : Vec) : Prop := v.length = N ∧ weight v % 2 = 0

theorem EvW.add {N : Nat} {u v : Vec} (hu : EvW N u) (hv : EvW N v) : EvW N (add u v) := by
  have := weight_add u v (by rw [hu.1, hv.1])
  exact ⟨by rw [add_length _ _ (by rw [hu.1, hv.1]), hu.1], by have := hu.2; have := hv.2; omega⟩

theorem EvW.zero (N : Nat) : EvW N (zero N) := ⟨by simp [XorPower.zero], by rw [weight_zero]⟩

theorem comb_evw (N : Nat) (L : List Vec) : ∀ T, (∀ v ∈ L, EvW N v) → EvW N (comb N L T) := by
  induction L with
  | nil => intro T _; cases T <;> exact EvW.zero N
  | cons v L ih =>
    intro T h
    have hv := h v (by simp)
    have hL : ∀ w ∈ L, EvW N w := fun w hw => h w (by simp [hw])
    match T with
    | [] => exact EvW.zero N
    | true :: T => exact hv.add (ih T hL)
    | false :: T => exact ih T hL

theorem form_comb_outE (N : Nat) (w : Vec) (L : List Vec) : ∀ T, T.length = L.length →
    (∀ v ∈ L, EvW N v) → (∀ v ∈ L, form v w = true) → form (comb N L T) w = parity T := by
  induction L with
  | nil =>
    intro T hT _ _
    have : T = [] := by simpa using hT
    subst this; exact form_zero _ w
  | cons v L ih =>
    intro T hT h hw
    have hv := h v (by simp)
    have hL : ∀ x ∈ L, EvW N x := fun x hx => h x (by simp [hx])
    have hwL : ∀ x ∈ L, form x w = true := fun x hx => hw x (by simp [hx])
    match T with
    | [] => simp at hT
    | true :: T =>
      simp only [comb, parity]
      rw [form_add _ _ _ (by rw [hv.1, (comb_evw N L T hL).1]), hw v (by simp),
        ih T (by simpa using hT) hL hwL]
    | false :: T =>
      simp only [comb, parity, Bool.false_xor]
      exact ih T (by simpa using hT) hL hwL

theorem form_comb_falseE (N : Nat) (w : Vec) (L : List Vec) : ∀ T,
    (∀ v ∈ L, EvW N v) → (∀ v ∈ L, form v w = false) → form (comb N L T) w = false := by
  induction L with
  | nil => intro T _ _; cases T <;> exact form_zero _ w
  | cons v L ih =>
    intro T h hw
    have hv := h v (by simp)
    have hL : ∀ x ∈ L, EvW N x := fun x hx => h x (by simp [hx])
    have hwL : ∀ x ∈ L, form x w = false := fun x hx => hw x (by simp [hx])
    match T with
    | [] => exact form_zero _ w
    | true :: T =>
      simp only [comb]
      rw [form_add _ _ _ (by rw [hv.1, (comb_evw N L T hL).1]), hw v (by simp), ih T hL hwL]; rfl
    | false :: T => exact ih T hL hwL

theorem form_selfE {N : Nat} {v : Vec} (h : EvW N v) : form v v = false := by
  unfold form; rw [common_self, h.2]; rfl

/-- Vectors of even weight with `quad = 1`, any two with an odd number of common 1s. -/
def AntiE (N : Nat) (L : List Vec) : Prop :=
  (∀ v ∈ L, EvW N v ∧ quad v = true) ∧ L.Pairwise fun u v => form u v = true

theorem AntiE.tail {N : Nat} {v : Vec} {L : List Vec} (h : AntiE N (v :: L)) : AntiE N L :=
  ⟨fun w hw => h.1 w (by simp [hw]), (List.pairwise_cons.1 h.2).2⟩

/-- The products of a sum with all the vectors of `L` show which vectors were added. -/
theorem form_combE (N : Nat) (L : List Vec) : ∀ T, T.length = L.length → AntiE N L →
    L.map (fun w => form (comb N L T) w) = T.map (fun t => parity T ^^ t) := by
  induction L with
  | nil =>
    intro T hT _
    have : T = [] := by simpa using hT
    subst this; rfl
  | cons v L ih =>
    intro T hT h
    have hvL := (List.pairwise_cons.1 h.2).1
    have hv := (h.1 v (by simp)).1
    have hL : ∀ x ∈ L, EvW N x := fun x hx => (h.1 x (by simp [hx])).1
    have hLv : ∀ x ∈ L, form x v = true := fun x hx => by rw [form_comm]; exact hvL x hx
    match T with
    | [] => simp at hT
    | t :: T =>
      have hT' : T.length = L.length := by simpa using hT
      have hrec := ih T hT' h.tail
      have hout := form_comb_outE N v L T hT' hL hLv
      have key : ∀ w, form (comb N (v :: L) (t :: T)) w =
          ((t && form v w) ^^ form (comb N L T) w) := by
        intro w
        cases t with
        | true =>
          simp only [comb, Bool.true_and]
          exact form_add _ _ _ (by rw [hv.1, (comb_evw N L T hL).1])
        | false => simp [comb]
      simp only [List.map_cons, List.cons.injEq]
      constructor
      · rw [key, form_selfE hv, hout]
        simp only [parity]
        cases t <;> cases parity T <;> rfl
      · have h1 : L.map (fun w => form (comb N (v :: L) (t :: T)) w) =
            (L.map (fun w => form (comb N L T) w)).map (fun s => t ^^ s) := by
          rw [List.map_map]
          refine List.map_congr_left fun w hw => ?_
          simp only [Function.comp]
          rw [key, hvL w hw, Bool.and_true]
        rw [h1, hrec, List.map_map]
        refine List.map_congr_left fun s _ => ?_
        simp only [Function.comp, parity, Bool.xor_assoc]

/-- The signed count over all subsets (as `total_comb`, for vectors of even weight). -/
theorem total_combE (N : Nat) (L : List Vec) : AntiE N L →
    total (fun T => sign (quad (comb N L T))) (allChoices L.length) =
        (counts (sign true) L.length).1 ∧
      total (fun T => sign (quad (comb N L T) ^^ parity T)) (allChoices L.length) =
        (counts (sign true) L.length).2 := by
  induction L with
  | nil =>
    intro _
    simp [allChoices, total, comb, quad_zero, parity, counts, sign]
  | cons v L ih =>
    intro h
    have hvL := (List.pairwise_cons.1 h.2).1
    have hv := h.1 v (by simp)
    have hL : ∀ x ∈ L, EvW N x := fun x hx => (h.1 x (by simp [hx])).1
    have hLv : ∀ x ∈ L, form x v = true := fun x hx => by rw [form_comm]; exact hvL x hx
    obtain ⟨ih1, ih2⟩ := ih h.tail
    have key : ∀ T ∈ allChoices L.length,
        quad (add v (comb N L T)) = ((true ^^ quad (comb N L T)) ^^ parity T) := by
      intro T hT
      have hg := comb_evw N L T hL
      rw [quad_add _ _ (by rw [hv.1.1, hg.1]) hv.1.2 hg.2, hv.2, form_comm,
        form_comb_outE N v L T (length_of_mem_allChoices _ T hT) hL hLv]
    simp only [List.length_cons, allChoices, total_append, total_map, comb, counts, parity,
      Bool.false_xor, ih1, ih2]
    constructor
    · congr 1
      rw [← ih2, ← total_mul]
      refine total_congr _ fun T hT => ?_
      rw [key T hT]
      cases quad (comb N L T) <;> cases parity T <;> rfl
    · rw [Int.sub_eq_add_neg]
      congr 1
      rw [← ih1, ← Int.neg_mul, ← total_mul]
      refine total_congr _ fun T hT => ?_
      rw [key T hT]
      cases quad (comb N L T) <;> cases parity T <;> rfl

/-! ## Blocks of equal parity -/

/-- `l` blocks of `n` bits, each with an even (`p = false`) or odd (`p = true`) number of 1s. -/
def Blk (n : Nat) (p : Bool) : Nat → Vec → Prop
  | 0, v => v = []
  | l + 1, v => ∃ c w, v = c ++ w ∧ c.length = n ∧ weight c % 2 = (if p then 1 else 0) ∧ Blk n p l w

/-- All such vectors. -/
def allBlk (n : Nat) (p : Bool) : Nat → List Vec
  | 0 => [[]]
  | l + 1 => (bits n p).flatMap fun c => (allBlk n p l).map (c ++ ·)

theorem Blk.length {n : Nat} {p : Bool} : ∀ {l v}, Blk n p l v → v.length = l * n
  | 0, v, h => by simp [show v = [] from h]
  | l + 1, v, h => by
    obtain ⟨c, w, rfl, hc, _, hw⟩ := h
    rw [List.length_append, hc, hw.length, Nat.succ_mul]; omega

theorem Blk.weight {n : Nat} {p : Bool} : ∀ {l v}, Blk n p l v →
    weight v % 2 = if p then l % 2 else 0
  | 0, v, h => by simp [show v = [] from h, XorPower.weight]
  | l + 1, v, h => by
    obtain ⟨c, w, rfl, _, he, hw⟩ := h
    have := hw.weight
    rw [weight_append]; cases p <;> simp at he this ⊢ <;> omega

theorem Blk.add {n : Nat} {p q : Bool} : ∀ {l u v}, Blk n p l u → Blk n q l v →
    Blk n (p ^^ q) l (add u v)
  | 0, u, v, hu, hv => by rw [show u = [] from hu, show v = [] from hv]; rfl
  | l + 1, u, v, hu, hv => by
    obtain ⟨c, w, rfl, hc, he, hw⟩ := hu
    obtain ⟨c', w', rfl, hc', he', hw'⟩ := hv
    have hl : c.length = c'.length := by omega
    have := weight_add c c' hl
    refine ⟨XorPower.add c c', XorPower.add w w', add_append _ _ _ _ hl,
      by rw [add_length _ _ hl, hc], ?_, hw.add hw'⟩
    cases p <;> cases q <;> simp at he he' ⊢ <;> omega

theorem good_blk {n : Nat} : ∀ {l v}, Good n l v ↔ Blk n false l v
  | 0, v => Iff.rfl
  | l + 1, v => by
    constructor
    · rintro ⟨c, w, rfl, hc, he, hw⟩; exact ⟨c, w, rfl, hc, by simpa using he, good_blk.1 hw⟩
    · rintro ⟨c, w, rfl, hc, he, hw⟩; exact ⟨c, w, rfl, hc, by simpa using he, good_blk.2 hw⟩

theorem allGood_blk (n : Nat) : ∀ l, allGood n l = allBlk n false l
  | 0 => rfl
  | l + 1 => by simp only [allGood, allBlk, allGood_blk n l]

theorem length_of_mem_bits : ∀ (n : Nat) (p : Bool), ∀ c ∈ bits n p, c.length = n
  | 0, p, c, h => by cases p <;> simp [bits] at h; simp [h]
  | n + 1, p, c, h => by
    rcases List.mem_append.1 h with h | h <;>
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      simp [length_of_mem_bits n _ d hd]

theorem mem_allBlk_iff (n : Nat) (p : Bool) : ∀ l v, v ∈ allBlk n p l ↔ Blk n p l v
  | 0, v => by simp [allBlk, Blk]
  | l + 1, v => by
    constructor
    · intro h
      obtain ⟨c, hc, h⟩ := List.mem_flatMap.1 h
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
      exact ⟨c, w, rfl, length_of_mem_bits n p c hc, by
        have := weight_mem_bits n p c hc; cases p <;> simpa using this,
        (mem_allBlk_iff n p l w).1 hw⟩
    · rintro ⟨c, w, rfl, hc, he, hw⟩
      refine List.mem_flatMap.2 ⟨c, ?_, List.mem_map.2 ⟨w, (mem_allBlk_iff n p l w).2 hw, rfl⟩⟩
      have := mem_bits c p (by cases p <;> simpa using he)
      rwa [hc] at this

theorem length_allBlk (m : Nat) (p : Bool) : ∀ l, (allBlk (m + 1) p l).length = 2 ^ (l * m)
  | 0 => by simp [allBlk]
  | l + 1 => by
    rw [allBlk, length_flatMap_const _ (2 ^ (l * m)) _ (by intro c _; simp [length_allBlk m p l]),
      length_bits, ← Nat.pow_add, Nat.succ_mul]
    congr 1; omega

theorem nodup_bits : ∀ (n : Nat) (p : Bool), (bits n p).Nodup
  | 0, p => by cases p <;> simp [bits]
  | n + 1, p => by
    refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.2 ((nodup_bits n p).imp fun h e => h (by simpa using e))
    · exact List.pairwise_map.2 ((nodup_bits n (!p)).imp fun h e => h (by simpa using e))
    · intro x hx y hy e
      obtain ⟨x', _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨y', _, rfl⟩ := List.mem_map.1 hy
      simp at e

theorem nodup_allBlk (n : Nat) (p : Bool) : ∀ l, (allBlk n p l).Nodup
  | 0 => by simp [allBlk]
  | l + 1 => by
    refine List.pairwise_flatMap.2 ⟨?_, ?_⟩
    · intro c _
      exact List.pairwise_map.2 ((nodup_allBlk n p l).imp fun h e => h (List.append_cancel_left e))
    · refine (nodup_bits n p).imp_of_mem ?_
      intro c c' hc hc' hne x hx y hy e
      obtain ⟨w, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨w', _, rfl⟩ := List.mem_map.1 hy
      have h1 := length_of_mem_bits n p c hc
      have h2 := length_of_mem_bits n p c' hc'
      exact hne (List.append_inj e (by omega)).1

/-! ## The strings of an odd collection of even length -/

theorem sv_blk (n : Nat) : ∀ x : Str, (∀ a ∈ x, a < n) → Blk n true x.length (sv n x)
  | [], _ => rfl
  | a :: x, h => ⟨cell n a n, sv n x, rfl, cell_length _ _ _, by
      rw [cell_one_weight]; simp [h a (by simp)], sv_blk n x fun b hb => h b (by simp [hb])⟩

theorem blk_zero (n : Nat) (p : Bool) (hp : p = false) : ∀ l, Blk n p l (zero (l * n)) := by
  subst hp; intro l; exact good_blk.1 (Good.zero n l)

/-- The vectors of the strings of an odd collection of length `l ≡ 2 (mod 4)`. -/
theorem antiE_sv {n l : Nat} {S : List Str} (h : OddSet n l S) (hl : l % 4 = 2) :
    AntiE (l * n) (S.map (sv n)) := by
  refine ⟨?_, ?_⟩
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    obtain ⟨h1, h2⟩ := h.1 x hx
    refine ⟨⟨by rw [sv_length, h1], by rw [sv_weight n x h2, h1]; omega⟩, ?_⟩
    unfold quad; rw [sv_weight n x h2, h1, hl]; rfl
  · refine List.pairwise_map.2 (h.2.imp_of_mem fun {x y} hx hy hd => ?_)
    obtain ⟨hx1, hx2⟩ := h.1 x hx
    obtain ⟨hy1, _⟩ := h.1 y hy
    have := sv_common n x y (by rw [hx1, hy1]) hx2
    unfold form; rw [hx1] at this
    have e : common (sv n x) (sv n y) % 2 = 1 := by omega
    simp [e]

theorem comb_blk (n l : Nat) : ∀ (S : List Str) (T : List Bool), T.length = S.length →
    (∀ x ∈ S, x.length = l ∧ ∀ a ∈ x, a < n) → Blk n (parity T) l (comb (l * n) (S.map (sv n)) T)
  | [], [], _, _ => blk_zero n _ rfl l
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: S, t :: T, hT, h => by
    have hx := h x (by simp)
    have ih := comb_blk n l S T (by simpa using hT) fun y hy => h y (by simp [hy])
    cases t with
    | true =>
      have := (hx.1 ▸ sv_blk n x hx.2).add ih
      simpa [comb, parity] using this
    | false => simpa [comb, parity] using ih

/-! ## Every vector is a sum of strings plus a vector orthogonal to all of them -/

/-- Which strings to add: those with product 1, or all others if that number is odd. -/
def tsel (xs : List Vec) (u : Vec) : List Bool :=
  if parity (xs.map fun x => form u x) then (xs.map fun x => form u x).map (fun t => !t)
  else xs.map fun x => form u x

theorem not_eq_xor : (fun t : Bool => !t) = (fun t => true ^^ t) := by
  funext t; cases t <;> rfl

theorem length_tsel (xs : List Vec) (u : Vec) : (tsel xs u).length = xs.length := by
  unfold tsel; split <;> simp

theorem tsel_spec {N : Nat} {xs : List Vec} (h : AntiE N xs) (he : xs.length % 2 = 0) (u : Vec) :
    xs.map (fun x => form (comb N xs (tsel xs u)) x) = xs.map fun x => form u x := by
  rw [form_combE N xs _ (length_tsel xs u) h]
  unfold tsel
  generalize hD : xs.map (fun x => form u x) = D
  have hDl : D.length = xs.length := by rw [← hD]; simp
  split
  · rename_i hp
    rw [not_eq_xor, parity_map, hp]
    have : ¬ D.length % 2 = 1 := by omega
    simp only [this, decide_false, Bool.and_false, Bool.false_xor, List.map_map]
    conv => rhs; rw [← List.map_id D]
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp, id]; cases t <;> rfl
  · rename_i hp
    simp only [Bool.not_eq_true] at hp
    rw [hp]
    conv => rhs; rw [← List.map_id D]
    refine List.map_congr_left fun t _ => ?_
    simp only [id]; cases t <;> rfl

theorem map_xor_eq : ∀ {U V : List Bool} {c d : Bool},
    U.map (fun t => c ^^ t) = V.map (fun t => d ^^ t) → V = U.map (fun t => (c ^^ d) ^^ t)
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, e => by simp at e
  | _ :: _, [], _, _, e => by simp at e
  | u :: U, v :: V, c, d, e => by
    simp only [List.map_cons, List.cons.injEq] at e ⊢
    refine ⟨?_, map_xor_eq e.2⟩
    have := e.1
    cases c <;> cases d <;> cases u <;> cases v <;> simp_all

theorem tsel_unique {N : Nat} {xs : List Vec} (h : AntiE N xs) (he : xs.length % 2 = 0)
    {T T' : List Bool} (hT : T.length = xs.length) (hT' : T'.length = xs.length) {k k' : Vec}
    (hk : k.length = N) (hk' : k'.length = N) (ok : ∀ x ∈ xs, form k x = false)
    (ok' : ∀ x ∈ xs, form k' x = false) (e : add (comb N xs T) k = add (comb N xs T') k') :
    T = T' := by
  have hg := (comb_evw N xs T fun v hv => (h.1 v hv).1).1
  have hg' := (comb_evw N xs T' fun v hv => (h.1 v hv).1).1
  have m : ∀ (U : List Bool) (j : Vec), U.length = xs.length → j.length = N →
      (∀ x ∈ xs, form j x = false) →
      xs.map (fun x => form (add (comb N xs U) j) x) = U.map (fun t => parity U ^^ t) := by
    intro U j hU hj okj
    have hc := (comb_evw N xs U fun v hv => (h.1 v hv).1).1
    rw [← form_combE N xs U hU h]
    refine List.map_congr_left fun x hx => ?_
    rw [form_add _ _ _ (by rw [hc, hj]), okj x hx, Bool.xor_false]
  have e2 := m T k hT hk ok
  rw [e, m T' k' hT' hk' ok'] at e2
  have e3 := map_xor_eq e2
  by_cases hp : parity T = parity T'
  · rw [hp, Bool.xor_self] at e3
    rw [e3]; conv => rhs; rw [← List.map_id T']
    exact List.map_congr_left fun t _ => by cases t <;> rfl
  · exfalso
    have hx : (parity T' ^^ parity T) = true := by
      cases h1 : parity T <;> cases h2 : parity T' <;> rw [h1, h2] at hp <;> simp at hp ⊢
    rw [hx] at e3
    apply hp
    rw [e3, parity_map]
    have : ¬ T'.length % 2 = 1 := by omega
    simp [this]

theorem add_comm' : ∀ (u v : Vec), add u v = add v u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: u, b :: v => by simp only [add, add_comm' u v, Bool.xor_comm]

theorem add_self_left : ∀ (u v : Vec), u.length = v.length → add u (add u v) = v
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: u, b :: v, h => by
    simp only [add, add_self_left u v (by simpa using h), List.cons.injEq, and_true]
    cases a <;> cases b <;> rfl

/-! ## The vectors `U` and the orthogonal part `H` -/

/-- The vectors whose `l` blocks all have the same parity. -/
def allU (n l : Nat) : List Vec := allBlk n false l ++ allBlk n true l

def InU (n l : Nat) (v : Vec) : Prop := Blk n false l v ∨ Blk n true l v

theorem InU.length {n l : Nat} {v : Vec} (h : InU n l v) : v.length = l * n :=
  h.elim Blk.length Blk.length

theorem mem_allU (n l : Nat) (v : Vec) : v ∈ allU n l ↔ InU n l v := by
  unfold allU InU; rw [List.mem_append, mem_allBlk_iff, mem_allBlk_iff]

theorem InU.add {n l : Nat} {u v : Vec} {p : Bool} (hu : InU n l u) (hv : Blk n p l v) :
    InU n l (add u v) := by
  rcases hu with hu | hu
  · have := hu.add hv; cases p <;> simp at this <;> simp [InU, this]
  · have := hu.add hv; cases p <;> simp at this <;> simp [InU, this]

theorem blk_disjoint {n l : Nat} (hl : 0 < l) {v : Vec} (h₁ : Blk n false l v)
    (h₂ : Blk n true l v) : False := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  obtain ⟨c, w, rfl, hc, he, _⟩ := h₁
  obtain ⟨c', w', e, hc', he', _⟩ := h₂
  have := (List.append_inj e (by omega)).1
  subst this
  simp at he he'; omega

theorem nodup_allU (n l : Nat) (hl : 0 < l) : (allU n l).Nodup := by
  refine List.nodup_append.2 ⟨nodup_allBlk n false l, nodup_allBlk n true l, ?_⟩
  intro a ha b hb e
  subst e
  exact blk_disjoint hl ((mem_allBlk_iff _ _ _ _).1 ha) ((mem_allBlk_iff _ _ _ _).1 hb)

theorem length_allU (m l : Nat) : (allU (m + 1) l).length = 2 * 2 ^ (l * m) := by
  rw [allU, List.length_append, length_allBlk, length_allBlk]; omega

/-- The members of `U` that are orthogonal to all the vectors of `xs`. -/
def hlist (n l : Nat) (xs : List Vec) : List Vec :=
  (allU n l).filter fun u => xs.all fun x => !form u x

theorem mem_hlist {n l : Nat} {xs : List Vec} {k : Vec} :
    k ∈ hlist n l xs ↔ InU n l k ∧ ∀ x ∈ xs, form k x = false := by
  unfold hlist
  rw [List.mem_filter, mem_allU, List.all_eq_true]
  simp

/-- All sums of some strings and a member of `H`. -/
def imgU (n l : Nat) (xs : List Vec) : List Vec :=
  (allChoices xs.length).flatMap fun T => (hlist n l xs).map fun k => add (comb (l * n) xs T) k

theorem mem_allChoices_of_length : ∀ (T : List Bool), T ∈ allChoices T.length
  | [] => by simp [allChoices]
  | t :: T => by
    have ih := mem_allChoices_of_length T
    cases t
    · exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨T, ih, rfl⟩))
    · exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨T, ih, rfl⟩))

theorem perm_of_nodup_sub [BEq α] [LawfulBEq α] {l₁ l₂ : List α} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (s₁ : ∀ x ∈ l₁, x ∈ l₂) (s₂ : ∀ x ∈ l₂, x ∈ l₁) : l₂.Perm l₁ := by
  obtain ⟨r, hr⟩ := perm_of_subset l₁ l₂ h₁ s₁
  have hn := hr.nodup_iff.1 h₂
  have : r = [] := by
    cases r with
    | nil => rfl
    | cons x r =>
      exfalso
      have hx : x ∈ l₂ := hr.mem_iff.2 (by simp)
      exact (List.nodup_append.1 hn).2.2 x (s₂ x hx) x (by simp) rfl
  rw [this, List.append_nil] at hr
  exact hr

/-- Every vector of `U` is, in exactly one way, a sum of strings plus a member of `H`. -/
theorem allU_perm {n l : Nat} {S : List Str} (h : OddSet n l S) (hl : l % 4 = 2)
    (he : S.length % 2 = 0) : (allU n l).Perm (imgU n l (S.map (sv n))) := by
  have ha := antiE_sv h hl
  have hlen : (S.map (sv n)).length % 2 = 0 := by simpa using he
  have hcomb : ∀ T, T.length = S.length → Blk n (parity T) l (comb (l * n) (S.map (sv n)) T) :=
    fun T hT => comb_blk n l S T hT h.1
  have nd : (imgU n l (S.map (sv n))).Nodup := by
    refine List.pairwise_flatMap.2 ⟨?_, ?_⟩
    · intro T hT
      have hT' := length_of_mem_allChoices _ T hT
      simp only [List.length_map] at hT'
      refine List.pairwise_map.2 (((nodup_allU n l (by omega)).sublist
        (List.filter_sublist (l := allU n l))).imp_of_mem ?_)
      intro a b hA hB hne e
      have hA' := (mem_hlist.1 hA).1.length
      have hB' := (mem_hlist.1 hB).1.length
      have hc := (hcomb T hT').length
      exact hne (add_cancel _ _ _ (by rw [hc, hA']) (by rw [hc, hB']) e)
    · refine (nodup_allChoices _).imp_of_mem ?_
      intro T T' hT hT' hne x hx y hy e
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
      obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hy
      exact hne (tsel_unique ha hlen (length_of_mem_allChoices _ T hT)
        (length_of_mem_allChoices _ T' hT') (mem_hlist.1 hk).1.length (mem_hlist.1 hk').1.length
        (mem_hlist.1 hk).2 (mem_hlist.1 hk').2 e)
  refine perm_of_nodup_sub nd (nodup_allU n l (by omega)) ?_ ?_
  · intro v hv
    obtain ⟨T, hT, hv⟩ := List.mem_flatMap.1 hv
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hv
    have hT' := length_of_mem_allChoices _ T hT
    simp only [List.length_map] at hT'
    rw [mem_allU, add_comm']
    exact (mem_hlist.1 hk).1.add (hcomb T hT')
  · intro u hu
    have hu' := (mem_allU n l u).1 hu
    have hT : (tsel (S.map (sv n)) u).length = S.length := by simp [length_tsel]
    have hc := hcomb _ hT
    refine List.mem_flatMap.2 ⟨tsel (S.map (sv n)) u, ?_,
      List.mem_map.2 ⟨add u (comb (l * n) (S.map (sv n)) (tsel (S.map (sv n)) u)), ?_, ?_⟩⟩
    · have := mem_allChoices_of_length (tsel (S.map (sv n)) u)
      rwa [hT, ← List.length_map (f := sv n)] at this
    · refine mem_hlist.2 ⟨hu'.add hc, fun x hx => ?_⟩
      have hxi := (List.map_inj_left.1 (tsel_spec ha hlen u)) x hx
      rw [form_add _ _ _ (by rw [hu'.length, hc.length]), ← hxi, Bool.xor_self]
    · rw [add_comm' u]
      exact add_self_left _ _ (by rw [hc.length, hu'.length])

/-! ## Counting -/

/-- `H` has `2^7` members when `S` has `6(n-2)` strings. -/
theorem length_hlist {n : Nat} {S : List Str} (h : OddSet n 6 S) (hn : n % 4 = 2)
    (hS : S.length = 6 * (n - 2)) : (hlist n 6 (S.map (sv n))).length = 128 := by
  have hp := (allU_perm h (by decide) (by omega)).length_eq
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 = (m + 1) + 1 by omega, length_allU, imgU,
    length_flatMap_const _ (hlist (m + 1 + 1) 6 (S.map (sv (m + 1 + 1)))).length _
      (by intro T _; simp), length_allChoices, List.length_map, hS] at hp
  have e : 2 * 2 ^ (6 * (m + 1)) = 2 ^ (6 * (m + 1 + 1 - 2)) * 128 := by
    rw [show m + 1 + 1 - 2 = m by omega, show 6 * (m + 1) = 6 * m + 6 by omega, Nat.pow_add]
    simp only [show (2 : Nat) ^ 6 = 64 by rfl]
    generalize 2 ^ (6 * m) = t
    omega
  rw [e] at hp
  exact (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) hp).symm

theorem isign_odd_pair (c c' w : Vec) (hc : weight c % 2 = 1) (hc' : weight c' % 2 = 1)
    (hw : weight w % 2 = 0) : isign (c ++ (c' ++ w)) = -(isign c * isign c' * isign w) := by
  simp only [isign, weight_append]
  rcases (by omega : weight c % 4 = 1 ∨ weight c % 4 = 3) with a | a <;>
    rcases (by omega : weight c' % 4 = 1 ∨ weight c' % 4 = 3) with b | b <;>
    rcases (by omega : weight w % 4 = 0 ∨ weight w % 4 = 2) with d | d <;>
    · simp only [a, b, d]
      first
        | (have e : (weight c + (weight c' + weight w)) % 4 = 0 := by omega); rw [e]; decide
        | (have e : (weight c + (weight c' + weight w)) % 4 = 2 := by omega); rw [e]; decide

theorem weight_mem_allBlk_true (n : Nat) : ∀ k, ∀ v ∈ allBlk n true (2 * k), weight v % 2 = 0 := by
  intro k v hv
  have := ((mem_allBlk_iff n true _ v).1 hv).weight
  simpa using this

/-- Blocks of odd weight, two at a time: `(i Im(1+i)^n)^2 = -Im(1+i)^n ^ 2`. -/
theorem total_allBlk_true (n : Nat) : ∀ k,
    total isign (allBlk n true (2 * k)) = (-((power n).2 * (power n).2)) ^ k
  | 0 => by simp [allBlk, total, isign, weight]
  | k + 1 => by
    have ih := total_allBlk_true n k
    have hb := (total_bits n).2
    have inner : ∀ c ∈ bits n true, total isign ((allBlk n true (2 * k + 1)).map (c ++ ·)) =
        -(isign c * (power n).2 * total isign (allBlk n true (2 * k))) := by
      intro c hc
      have hcw := weight_mem_bits n true c hc
      simp at hcw
      rw [allBlk, List.map_flatMap, total_flatMap]
      have e1 : ∀ c' ∈ bits n true,
          total isign (((allBlk n true (2 * k)).map (c' ++ ·)).map (c ++ ·)) =
            -(isign c * total isign (allBlk n true (2 * k))) * isign c' := by
        intro c' hc'
        have hcw' := weight_mem_bits n true c' hc'
        simp at hcw'
        rw [List.map_map, total_map]
        have e2 : ∀ w ∈ allBlk n true (2 * k), isign (((c ++ ·) ∘ (c' ++ ·)) w) =
            (-(isign c * isign c')) * isign w := by
          intro w hw
          simp only [Function.comp]
          rw [isign_odd_pair c c' w hcw hcw' (weight_mem_allBlk_true n k w hw), Int.neg_mul]
        rw [total_congr _ e2, total_mul]
        simp only [Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      rw [total_congr _ e1, total_mul, hb]
      simp only [Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, allBlk, total_flatMap, total_congr _ inner]
    have e3 : ∀ c ∈ bits n true, -(isign c * (power n).2 * total isign (allBlk n true (2 * k))) =
        -((power n).2 * total isign (allBlk n true (2 * k))) * isign c := by
      intro c _
      simp only [Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [total_congr _ e3, total_mul, hb, ih, Int.pow_succ]
    simp only [Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem power_two_mod_four (k : Nat) : power (4 * k + 2) = (0, 2 * (-4) ^ k) := by
  simp only [power, power_four]
  ext <;> simp <;> omega

theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> rfl

theorem two_sq (a : Int) : 2 * a * (2 * a) = 4 * (a * a) := by
  rw [Int.mul_assoc, Int.mul_left_comm a 2 a, ← Int.mul_assoc]; rfl

theorem neg_four_cube (X : Int) : (-(4 * X)) ^ 3 = -(64 * X ^ 3) := by
  rw [Int.neg_pow, Int.mul_pow, show ((-1 : Int) ^ (3 % 2)) = -1 by rfl,
    show (4 : Int) ^ 3 = 64 by rfl, Int.neg_one_mul]

/-- The signed count over `U`: the even blocks give `0`, the odd ones `-2^(3n)`. -/
theorem total_allU (k : Nat) : total isign (allU (4 * k + 2) 6) = -(64 * (-4 : Int) ^ (6 * k)) := by
  rw [allU, total_append, ← allGood_blk, total_allGood, power_two_mod_four,
    show 6 = 2 * 3 by rfl, total_allBlk_true, power_two_mod_four]
  simp only
  rw [two_sq, ← Int.pow_add, neg_four_cube, ← Int.pow_mul, show (k + k) * 3 = 6 * k by omega,
    show (0 : Int) ^ (2 * 3) = 0 by rfl, Int.zero_add]

/-- The signed count over the sums `x_T + h` splits into a product. -/
theorem total_imgU {n l : Nat} {S : List Str} (h : OddSet n l S) (hl : l % 4 = 2) :
    total isign (imgU n l (S.map (sv n))) =
      total (fun T => sign (quad (comb (l * n) (S.map (sv n)) T)))
        (allChoices (S.map (sv n)).length) *
        total (fun k => sign (quad k)) (hlist n l (S.map (sv n))) := by
  have ha := antiE_sv h hl
  have hev : ∀ v ∈ S.map (sv n), EvW (l * n) v := fun v hv => (ha.1 v hv).1
  unfold imgU
  rw [total_flatMap, Int.mul_comm, ← total_mul]
  refine total_congr _ fun T _ => ?_
  rw [total_map, Int.mul_comm, ← total_mul]
  refine total_congr _ fun k hk => ?_
  obtain ⟨hkU, hko⟩ := mem_hlist.1 hk
  have hc := comb_evw (l * n) _ T hev
  have hkw : weight k % 2 = 0 := by
    rcases hkU with hk' | hk'
    · have := hk'.weight; simpa using this
    · have := hk'.weight; simp at this; omega
  have hf : form (comb (l * n) (S.map (sv n)) T) k = false :=
    form_comb_falseE _ k _ T hev fun v hv => by rw [form_comm]; exact hko v hv
  rw [isign_even _ (by have := weight_add _ _ (show (comb (l * n) (S.map (sv n)) T).length =
      k.length by rw [hc.1, hkU.length]); have := hc.2; omega),
    quad_add _ _ (by rw [hc.1, hkU.length]) hc.2 hkw, hf, Bool.xor_false, sign_xor]

/-- With `6(n-2)` strings, the members of `H` have signed count `-64`. -/
theorem total_hlist {n : Nat} {S : List Str} (h : OddSet n 6 S) (hn : n % 4 = 2)
    (hS : S.length = 6 * (n - 2)) : total (fun k => sign (quad k)) (hlist n 6 (S.map (sv n))) = -64 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
  have ha := antiE_sv h (by decide)
  have e1 := total_perm isign (allU_perm h (by decide) (by omega))
  rw [total_allU, total_imgU h (by decide), (total_combE _ _ ha).1, List.length_map, hS,
    show 6 * (4 * k + 2 - 2) = 4 * (6 * k) by omega, counts_mul_four] at e1
  have e2 : (-4 : Int) ^ (6 * k) * (-64) = (-4 : Int) ^ (6 * k) *
      total (fun k => sign (quad k)) (hlist (4 * k + 2) 6 (S.map (sv (4 * k + 2)))) := by
    rw [← e1, Int.mul_neg, Int.mul_comm]
  exact (Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (by decide)) e2).symm

/-! ## The key fact: `quad = 1` on `H`, except on the sums of an even number of `1_j` -/

theorem total_sign_count (f : α → Bool) : ∀ L : List α,
    total (fun x => sign (f x)) L + L.length = 2 * (L.filter fun x => !f x).length
  | [] => rfl
  | x :: L => by
    have ih := total_sign_count f L
    simp only [total, List.length_cons, List.filter_cons]
    cases hx : f x
    · simp only [Bool.not_false, ite_true, List.length_cons]
      rw [show sign false = 1 from rfl]; omega
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      rw [show sign true = -1 from rfl]; omega

/-- The sums of an even number of all-ones blocks. -/
def rlist (n : Nat) : List Vec := ((allChoices 6).filter fun a => !parity a).map (blocks n)

theorem length_rlist (n : Nat) : (rlist n).length = 32 := by
  unfold rlist; rw [List.length_map]; decide

theorem common_blocks_sv (n : Nat) : ∀ (a : List Bool) (x : Str), a.length = x.length →
    (∀ c ∈ x, c < n) → common (blocks n a) (sv n x) % 2 = if parity a then 1 else 0
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | b :: a, y :: x, h, hx => by
    have ih := common_blocks_sv n a x (by simpa using h) fun c hc => hx c (by simp [hc])
    have hy := hx y (by simp)
    simp only [blocks, sv, parity]
    rw [common_append _ _ _ _ (by simp [cell_length])]
    have h1 : common (List.replicate n b) (cell n y n) = if b then 1 else 0 := by
      have := common_replicate (cell n y n) b
      rw [cell_length] at this
      rw [common_comm, this, cell_one_weight]
      simp [hy]
    rw [h1]
    cases b <;> rcases Bool.eq_false_or_eq_true (parity a) with hp | hp <;> simp [hp] at ih ⊢ <;> omega

theorem form_blocks_sv (n : Nat) (a : List Bool) (x : Str) (h : a.length = x.length)
    (hx : ∀ c ∈ x, c < n) : form (blocks n a) (sv n x) = parity a := by
  have := common_blocks_sv n a x h hx
  unfold form
  rcases Bool.eq_false_or_eq_true (parity a) with hp | hp <;> simp [hp] at this ⊢ <;> omega

theorem weight_blocks_mod (n : Nat) (hn : n % 4 = 2) : ∀ a : List Bool,
    weight (blocks n a) % 4 = if parity a then 2 else 0
  | [] => rfl
  | b :: a => by
    have ih := weight_blocks_mod n hn a
    simp only [blocks, weight_append, weight_replicate, parity]
    cases b <;> rcases Bool.eq_false_or_eq_true (parity a) with hp | hp <;> simp [hp] at ih ⊢ <;> omega

theorem rlist_sub {n : Nat} {S : List Str} (h : OddSet n 6 S) (hn : n % 4 = 2) :
    ∀ r ∈ rlist n, r ∈ hlist n 6 (S.map (sv n)) ∧ quad r = false := by
  intro r hr
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
  obtain ⟨ha1, ha2⟩ := List.mem_filter.1 ha
  have hal := length_of_mem_allChoices _ a ha1
  simp at ha2
  refine ⟨mem_hlist.2 ⟨Or.inl ?_, fun x hx => ?_⟩, ?_⟩
  · have := blocks_good n (by omega) a
    rw [hal] at this
    exact good_blk.1 this
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [form_blocks_sv n a y (by rw [hal, (h.1 y hy).1]) (h.1 y hy).2, ha2]
  · unfold quad; rw [weight_blocks_mod n hn a, ha2]; rfl

theorem nodup_rlist (n : Nat) (hn : 0 < n) : (rlist n).Nodup := by
  unfold rlist
  refine List.pairwise_map.2 (((nodup_allChoices 6).sublist List.filter_sublist).imp_of_mem ?_)
  intro a b ha hb hne e
  have h1 := length_of_mem_allChoices _ a (List.mem_filter.1 ha).1
  have h2 := length_of_mem_allChoices _ b (List.mem_filter.1 hb).1
  exact hne (blocks_inj n hn a b (by omega) e)

/-- **Key fact.** A member of `H` with `quad = 0` is a sum of an even number of all-ones blocks. -/
theorem key {n : Nat} {S : List Str} (h : OddSet n 6 S) (hn : n % 4 = 2)
    (hS : S.length = 6 * (n - 2)) {k : Vec} (hk : k ∈ hlist n 6 (S.map (sv n)))
    (hq : quad k = false) : k ∈ rlist n := by
  have c1 := total_sign_count quad (hlist n 6 (S.map (sv n)))
  rw [total_hlist h hn hS, length_hlist h hn hS] at c1
  have c2 : ((hlist n 6 (S.map (sv n))).filter fun x => !quad x).length = 32 := by omega
  obtain ⟨r, hr⟩ := perm_of_subset (rlist n) ((hlist n 6 (S.map (sv n))).filter fun x => !quad x)
    (nodup_rlist n (by omega)) fun x hx => by
      obtain ⟨h1, h2⟩ := rlist_sub h hn x hx
      exact List.mem_filter.2 ⟨h1, by simp [h2]⟩
  have hl := hr.length_eq
  rw [c2, List.length_append, length_rlist] at hl
  have : r = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst this
  rw [List.append_nil] at hr
  exact hr.mem_iff.1 (List.mem_filter.2 ⟨hk, by simp [hq]⟩)

/-! ## Single positions and pairs of symbols -/

/-- `l` blocks of `n` bits with a single 1, at symbol `c` of block `q`. -/
def pt (n : Nat) : Nat → Nat → Nat → Vec
  | 0, _, _ => []
  | l + 1, 0, c => cell n c n ++ zero (l * n)
  | l + 1, q + 1, c => zero n ++ pt n l q c

theorem pt_length (n : Nat) : ∀ l q c, (pt n l q c).length = l * n
  | 0, _, _ => by simp [pt]
  | l + 1, 0, c => by simp [pt, cell_length, XorPower.zero, Nat.succ_mul]; omega
  | l + 1, q + 1, c => by simp [pt, XorPower.zero, pt_length n l q c, Nat.succ_mul]; omega

theorem common_zero_right (N : Nat) (v : Vec) : common v (zero N) = 0 := by
  rw [common_comm, common_zero]

theorem form_sv_pt (n : Nat) : ∀ (x : Str) (q c : Nat), q < x.length → c < n →
    (∀ a ∈ x, a < n) → form (sv n x) (pt n x.length q c) = decide (sym x q = c)
  | [], _, _, h, _, _ => by simp at h
  | a :: x, 0, c, _, hc, hx => by
    have ha := hx a (by simp)
    unfold form
    simp only [sv, pt, List.length_cons]
    rw [common_append _ _ _ _ (by rw [cell_length, cell_length]), common_zero_right,
      cell_one_common n a c n (Nat.le_refl n)]
    simp only [sym, List.getD_cons_zero]
    by_cases e : a = c <;> simp [e, ha, hc]
  | a :: x, q + 1, c, hq, hc, hx => by
    have ih := form_sv_pt n x q c (by simpa using hq) hc fun b hb => hx b (by simp [hb])
    unfold form at ih ⊢
    simp only [sv, pt, List.length_cons]
    rw [common_append _ _ _ _ (by simp [cell_length, XorPower.zero]), common_zero_right,
      Nat.zero_add, ih]
    rfl

theorem form_blocks_pt (n : Nat) : ∀ (r : List Bool) (q c : Nat), q < r.length → c < n →
    form (blocks n r) (pt n r.length q c) = r.getD q false
  | [], _, _, h, _ => by simp at h
  | b :: r, 0, c, _, hc => by
    unfold form
    simp only [blocks, pt, List.length_cons]
    rw [common_append _ _ _ _ (by simp [cell_length]), common_zero_right, Nat.add_zero]
    have := common_replicate (cell n c n) b
    rw [cell_length] at this
    rw [common_comm, this, cell_one_weight]
    cases b <;> simp [hc]
  | b :: r, q + 1, c, hq, hc => by
    have ih := form_blocks_pt n r q c (by simpa using hq) hc
    unfold form at ih ⊢
    simp only [blocks, pt, List.length_cons]
    rw [common_append _ _ _ _ (by simp [XorPower.zero]), common_zero_right, Nat.zero_add, ih]
    rfl

theorem comb_length (N : Nat) : ∀ (L : List Vec) (T : List Bool), (∀ v ∈ L, v.length = N) →
    (comb N L T).length = N
  | [], T, _ => by cases T <;> simp [comb, XorPower.zero]
  | _ :: _, [], _ => by simp [comb, XorPower.zero]
  | v :: L, true :: T, h => by
    have ih := comb_length N L T fun u hu => h u (by simp [hu])
    simp only [comb]; rw [add_length _ _ (by rw [h v (by simp), ih])]; exact h v (by simp)
  | v :: L, false :: T, h => comb_length N L T fun u hu => h u (by simp [hu])

/-- The product with a sum of chosen vectors adds up the products with the chosen ones. -/
theorem form_comb_lin (N : Nat) (w : Vec) : ∀ (L : List Vec) (T : List Bool),
    T.length = L.length → (∀ v ∈ L, v.length = N) →
    form (comb N L T) w = parity (List.zipWith (· && ·) T (L.map fun v => form v w))
  | [], [], _, _ => form_zero _ w
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | v :: L, t :: T, hT, hL => by
    have ih := form_comb_lin N w L T (by simpa using hT) fun u hu => hL u (by simp [hu])
    have hc : (comb N L T).length = N := comb_length N L T fun u hu => hL u (by simp [hu])
    cases t
    · simp only [comb, List.map_cons, List.zipWith_cons_cons, Bool.false_and, parity,
        Bool.false_xor, ih]
    · simp only [comb, List.map_cons, List.zipWith_cons_cons, Bool.true_and, parity]
      rw [form_add _ _ _ (by rw [hL v (by simp), hc]), ih]

theorem weight_pt (n : Nat) : ∀ l q c, q < l → c < n → weight (pt n l q c) = 1
  | 0, _, _, h, _ => by simp at h
  | l + 1, 0, c, _, hc => by simp [pt, weight_append, cell_one_weight, hc, weight_zero]
  | l + 1, q + 1, c, hq, hc => by
    simp [pt, weight_append, weight_zero, weight_pt n l q c (by omega) hc]

theorem common_pt (n : Nat) : ∀ l q a b, q < l → a < n →
    common (pt n l q a) (pt n l q b) = if a = b then 1 else 0
  | 0, _, _, _, h, _ => by simp at h
  | l + 1, 0, a, b, _, ha => by
    simp only [pt]
    rw [common_append _ _ _ _ (by rw [cell_length, cell_length]), common_zero_right,
      cell_one_common n a b n (Nat.le_refl n)]
    by_cases e : a = b
    · subst e; simp [ha]
    · simp [e]
  | l + 1, q + 1, a, b, hq, ha => by
    simp only [pt]
    rw [common_append _ _ _ _ (by simp [XorPower.zero]), common_zero, Nat.zero_add,
      common_pt n l q a b (by omega) ha]

theorem blk_pt_pair (n : Nat) : ∀ l q a b, q < l → a < n → b < n →
    Blk n false l (add (pt n l q a) (pt n l q b))
  | 0, _, _, _, h, _, _ => by simp at h
  | l + 1, 0, a, b, _, ha, hb => by
    simp only [pt]
    rw [add_append _ _ _ _ (by rw [cell_length, cell_length]),
      add_zero_left _ _ (by simp [XorPower.zero])]
    refine ⟨_, _, rfl, by rw [add_length _ _ (by rw [cell_length, cell_length]), cell_length], ?_,
      blk_zero n false rfl l⟩
    have hw := weight_add (cell n a n) (cell n b n) (by rw [cell_length, cell_length])
    rw [cell_one_weight, cell_one_weight, cell_one_common n a b n (Nat.le_refl n)] at hw
    simp only [ha, hb, ↓reduceIte] at hw
    simp only [Bool.false_eq_true, ↓reduceIte]
    split at hw <;> omega
  | l + 1, q + 1, a, b, hq, ha, hb => by
    simp only [pt]
    rw [add_append _ _ _ _ (by simp [XorPower.zero]), add_zero_left _ _ (by simp [XorPower.zero])]
    exact ⟨_, _, rfl, by simp [XorPower.zero], by rw [weight_zero]; rfl,
      blk_pt_pair n l q a b (by omega) ha hb⟩

/-- The vector with 1s at the symbols `a` and `b` of block `p`. -/
def pv (n p a b : Nat) : Vec := add (pt n 6 p a) (pt n 6 p b)

theorem pv_length (n p a b : Nat) : (pv n p a b).length = 6 * n := by
  unfold pv; rw [add_length _ _ (by rw [pt_length, pt_length]), pt_length]

theorem pv_weight (n p a b : Nat) (hp : p < 6) (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    weight (pv n p a b) = 2 := by
  have := weight_add (pt n 6 p a) (pt n 6 p b) (by rw [pt_length, pt_length])
  rw [weight_pt n 6 p a hp ha, weight_pt n 6 p b hp hb, common_pt n 6 p a b hp ha] at this
  simp [hab] at this
  unfold pv; omega

theorem form_pv_sv (n p a b : Nat) (x : Str) (hx : x.length = 6) (hxn : ∀ c ∈ x, c < n)
    (hp : p < 6) (ha : a < n) (hb : b < n) :
    form (pv n p a b) (sv n x) = (decide (sym x p = a) ^^ decide (sym x p = b)) := by
  unfold pv
  rw [form_add _ _ _ (by rw [pt_length, pt_length]), form_comm, form_comm (pt n 6 p b), ← hx,
    form_sv_pt n x p a (by omega) ha hxn, form_sv_pt n x p b (by omega) hb hxn]

/-- `c (c + 1) / 2` is odd. -/
def tri (c : Nat) : Bool := decide (c % 4 = 1 ∨ c % 4 = 2)

theorem quad_combE {N : Nat} : ∀ (L : List Vec), AntiE N L → ∀ T, T.length = L.length →
    quad (comb N L T) = tri (T.count true)
  | [], _, T, hT => by
    have : T = [] := by simpa using hT
    subst this; simp [comb, quad_zero, tri]
  | v :: L, h, t :: T, hT => by
    have hv := h.1 v (by simp)
    have hvL := (List.pairwise_cons.1 h.2).1
    have hL : ∀ x ∈ L, EvW N x := fun x hx => (h.1 x (by simp [hx])).1
    have ih := quad_combE L h.tail T (by simpa using hT)
    cases t
    · simp only [comb, List.count_cons, ih]; simp
    · simp only [comb]
      have hc := comb_evw N L T hL
      rw [quad_add _ _ (by rw [hv.1.1, hc.1]) hv.1.2 hc.2, hv.2, ih, form_comm,
        form_comb_outE N v L T (by simpa using hT) hL fun x hx => by rw [form_comm]; exact hvL x hx,
        parity_eq, List.count_cons]
      simp only [tri, beq_self_eq_true, ite_true]
      rcases (by omega : T.count true % 4 = 0 ∨ T.count true % 4 = 1 ∨ T.count true % 4 = 2 ∨
        T.count true % 4 = 3) with e | e | e | e
      all_goals
        have e2 : (T.count true + 1) % 4 = (T.count true % 4 + 1) % 4 := by omega
        simp [e, e2]
        omega

theorem zipWith_map_same (g : β → γ → δ) (f : α → β) (h : α → γ) : ∀ S : List α,
    List.zipWith g (S.map f) (S.map h) = S.map fun x => g (f x) (h x)
  | [] => rfl
  | x :: S => by simp [zipWith_map_same g f h S]

theorem form_comb_S (N : Nat) (e : α → Vec) (f : α → Bool) (w : Vec) (S : List α)
    (hl : ∀ x ∈ S, (e x).length = N) :
    form (comb N (S.map e) (S.map f)) w = parity (S.map fun x => f x && form (e x) w) := by
  rw [form_comb_lin N w (S.map e) (S.map f) (by simp)
    (by intro v hv; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv; exact hl x hx), List.map_map,
    zipWith_map_same]
  rfl

theorem countP_le_length' (f : α → Bool) (S : List α) : S.countP f ≤ S.length :=
  List.countP_le_length

theorem countP_xor_not (P : Bool) (f : α → Bool) (S : List α) :
    S.countP (fun x => P ^^ f x) = if P then S.length - S.countP f else S.countP f := by
  cases P
  · simp
  · simp only [Bool.true_xor, ite_true]
    have : S.length = S.countP f + S.countP (fun x => decide ¬ f x = true) :=
      List.length_eq_countP_add_countP f
    have e : S.countP (fun x => !f x) = S.countP (fun x => ¬ f x = true) := by
      congr 1
    rw [e]; omega

/-! ## The member of `H` that belongs to a pair of symbols -/

section pair
variable {n : Nat} {S : List Str} (h : OddSet n 6 S) {p a b : Nat}

/-- Strings with symbol `a` or `b` at place `p` (for `a ≠ b`). -/
def dab (p a b : Nat) (x : Str) : Bool := decide (sym x p = a) ^^ decide (sym x p = b)

/-- `pv` plus the strings it meets (or the others, if their number is odd): a member of `H`. -/
def wv (n : Nat) (S : List Str) (p a b : Nat) : Vec :=
  add (pv n p a b) (comb (6 * n) (S.map (sv n)) (tsel (S.map (sv n)) (pv n p a b)))

include h in
theorem forms_pv (hp : p < 6) (ha : a < n) (hb : b < n) :
    (S.map (sv n)).map (fun x => form (pv n p a b) x) = S.map (dab p a b) := by
  rw [List.map_map]
  refine List.map_congr_left fun x hx => ?_
  simp only [Function.comp]
  exact form_pv_sv n p a b x (h.1 x hx).1 (h.1 x hx).2 hp ha hb

include h in
theorem tsel_pv (hp : p < 6) (ha : a < n) (hb : b < n) :
    tsel (S.map (sv n)) (pv n p a b) =
      S.map fun x => parity (S.map (dab p a b)) ^^ dab p a b x := by
  unfold tsel
  rw [forms_pv h hp ha hb]
  split
  · rename_i hP; rw [hP, List.map_map]
    exact List.map_congr_left fun x _ => by simp only [Function.comp]; cases dab p a b x <;> rfl
  · rename_i hP; simp only [Bool.not_eq_true] at hP; rw [hP]; simp

include h in
theorem wv_mem (he : S.length % 2 = 0) (hp : p < 6) (ha : a < n) (hb : b < n) :
    wv n S p a b ∈ hlist n 6 (S.map (sv n)) := by
  have hA := antiE_sv h (by decide)
  have hlen : (S.map (sv n)).length % 2 = 0 := by simpa using he
  have hT : (tsel (S.map (sv n)) (pv n p a b)).length = S.length := by simp [length_tsel]
  have hc := comb_blk n 6 S _ hT h.1
  have hpv : Blk n false 6 (pv n p a b) := blk_pt_pair n 6 p a b hp ha hb
  refine mem_hlist.2 ⟨InU.add (Or.inl hpv) hc, fun x hx => ?_⟩
  have hxi := (List.map_inj_left.1 (tsel_spec hA hlen (pv n p a b))) x hx
  unfold wv
  rw [form_add _ _ _ (by rw [hpv.length, hc.length]), ← hxi, Bool.xor_self]

include h in
theorem quad_wv (hp : p < 6) (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    quad (wv n S p a b) = !tri (S.countP fun x => parity (S.map (dab p a b)) ^^ dab p a b x) := by
  have hA := antiE_sv h (by decide)
  have hev : ∀ v ∈ S.map (sv n), EvW (6 * n) v := fun v hv => (hA.1 v hv).1
  have hl : ∀ x ∈ S, (sv n x).length = 6 * n := fun x hx => by rw [sv_length, (h.1 x hx).1]
  unfold wv
  rw [tsel_pv h hp ha hb]
  have hc := comb_evw (6 * n) _ (S.map fun x => parity (S.map (dab p a b)) ^^ dab p a b x) hev
  have hw := pv_weight n p a b hp ha hb hab
  have hq : quad (pv n p a b) = true := by unfold quad; rw [hw]; rfl
  have hf : form (pv n p a b) (comb (6 * n) (S.map (sv n))
      (S.map fun x => parity (S.map (dab p a b)) ^^ dab p a b x)) = false := by
    rw [form_comm, form_comb_S _ _ _ _ _ hl]
    have : ∀ x ∈ S, ((parity (S.map (dab p a b)) ^^ dab p a b x) && form (sv n x) (pv n p a b)) =
        (!parity (S.map (dab p a b)) && dab p a b x) := by
      intro x hx
      rw [form_comm, form_pv_sv n p a b x (h.1 x hx).1 (h.1 x hx).2 hp ha hb]
      generalize parity (S.map (dab p a b)) = P
      unfold dab
      cases P <;> cases decide (sym x p = a) <;> cases decide (sym x p = b) <;> rfl
    rw [List.map_congr_left this]
    cases hP : parity (S.map (dab p a b))
    · simp only [Bool.not_false, Bool.true_and]; exact hP
    · simp [parity_countP]
  rw [quad_add _ _ (by rw [pv_length, hc.1]) (by rw [hw]) hc.2, hq, hf,
    quad_combE _ hA _ (by simp), count_true_map]
  cases tri (S.countP fun x => parity (S.map (dab p a b)) ^^ dab p a b x) <;> rfl

end pair

theorem sumTo_par_except (f : Nat → Nat) (a b : Nat) (hab : a ≠ b) : ∀ k,
    (∀ c, c < k → c ≠ a → c ≠ b → f c % 2 = 1) →
    sumTo f k % 2 = (k + (if a < k then f a + 1 else 0) + (if b < k then f b + 1 else 0)) % 2
  | 0, _ => rfl
  | k + 1, h => by
    have ih := sumTo_par_except f a b hab k fun c hc => h c (by omega)
    simp only [sumTo]
    by_cases e1 : k = a
    · subst e1
      have : ¬ (b = k) := fun e => hab e.symm
      by_cases hb : b < k
      · simp [hb, show b < k + 1 by omega] at ih ⊢; omega
      · have : ¬ b < k + 1 := by omega
        simp [hb, this] at ih ⊢; omega
    · by_cases e2 : k = b
      · subst e2
        by_cases ha : a < k
        · simp [ha, show a < k + 1 by omega] at ih ⊢; omega
        · have : ¬ a < k + 1 := by omega
          simp [ha, this] at ih ⊢; omega
      · have hk := h k (by omega) e1 e2
        have e3 : (a < k + 1) = (a < k) := by simp; omega
        have e4 : (b < k + 1) = (b < k) := by simp; omega
        simp only [e3, e4]
        generalize (if a < k then f a + 1 else 0) = A at ih ⊢
        generalize (if b < k then f b + 1 else 0) = B at ih ⊢
        omega

theorem sumTo_freq (p n : Nat) : ∀ S : List Str, (∀ x ∈ S, sym x p < n) →
    sumTo (fun c => freq S p c) n = S.length
  | [], _ => sumTo_zero _ n fun _ _ => rfl
  | x :: S, h => by
    have ih := sumTo_freq p n S fun y hy => h y (by simp [hy])
    have e1 := sumTo_add (fun c => freq S p c) (fun c => if sym x p = c then 1 else 0) n
    have e2 := sumTo_single (fun c => if sym x p = c then 1 else 0) n (sym x p) (h x (by simp))
      fun j _ hj => by simp [Ne.symm hj]
    have e3 : sumTo (fun c => freq (x :: S) p c) n =
        sumTo (fun c => freq S p c + if sym x p = c then 1 else 0) n :=
      sumTo_congr n fun j _ => freq_cons x S p j
    rw [e3, e1, e2, ih, List.length_cons]; simp

theorem common_pt_pt (n : Nat) : ∀ l p q a c, p < l → q < l → a < n →
    common (pt n l p a) (pt n l q c) = if p = q ∧ a = c then 1 else 0
  | 0, _, _, _, _, h, _, _ => by simp at h
  | l + 1, 0, 0, a, c, _, _, ha => by
    rw [common_pt n (l + 1) 0 a c (by omega) ha]; by_cases e : a = c <;> simp [e]
  | l + 1, 0, q + 1, a, c, _, _, _ => by
    simp only [pt]
    rw [common_append _ _ _ _ (by simp [cell_length, XorPower.zero]), common_zero_right,
      common_zero]; simp
  | l + 1, p + 1, 0, a, c, _, _, _ => by
    simp only [pt]
    rw [common_append _ _ _ _ (by simp [cell_length, XorPower.zero]), common_zero,
      common_zero_right]; simp
  | l + 1, p + 1, q + 1, a, c, hp, hq, ha => by
    have ih := common_pt_pt n l p q a c (by omega) (by omega) ha
    simp only [pt]
    rw [common_append _ _ _ _ (by simp [XorPower.zero]), common_zero, Nat.zero_add, ih]
    simp

theorem form_pt_pt (n l p q a c : Nat) (hp : p < l) (hq : q < l) (ha : a < n) :
    form (pt n l p a) (pt n l q c) = decide (p = q ∧ a = c) := by
  unfold form
  rw [common_pt_pt n l p q a c hp hq ha]
  by_cases e : p = q ∧ a = c <;> simp [e]

/-! ## Two symbols with the same label -/

section label
variable {n : Nat} {S : List Str} (h : OddSet n 6 S) {p a b : Nat}

theorem countP_dab (hab : a ≠ b) (S : List Str) :
    S.countP (dab p a b) = freq S p a + freq S p b := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    simp only [List.countP_cons, freq, ih] at *
    unfold dab
    by_cases e1 : sym x p = a <;> by_cases e2 : sym x p = b <;>
      simp [e1, e2, hab, Ne.symm hab] at * <;> omega

theorem lt_three_other (a b : Nat) : ∃ c, c < 3 ∧ c ≠ a ∧ c ≠ b := by
  by_cases h0 : 0 ≠ a ∧ 0 ≠ b
  · exact ⟨0, by omega, h0.1, h0.2⟩
  · by_cases h1 : 1 ≠ a ∧ 1 ≠ b
    · exact ⟨1, by omega, h1.1, h1.2⟩
    · exact ⟨2, by omega, by omega, by omega⟩

include h in
/-- The product of `w` with a single position. -/
theorem form_wv_pt (hp : p < 6) (ha : a < n) (hb : b < n) {q c : Nat}
    (hq : q < 6) (hc : c < n) :
    form (wv n S p a b) (pt n 6 q c) =
      ((decide (p = q ∧ a = c) ^^ decide (p = q ∧ b = c)) ^^
        parity (S.map fun x => (parity (S.map (dab p a b)) ^^ dab p a b x) && decide (sym x q = c))) := by
  have hl : ∀ x ∈ S, (sv n x).length = 6 * n := fun x hx => by rw [sv_length, (h.1 x hx).1]
  unfold wv
  rw [tsel_pv h hp ha hb, form_add _ _ _ (by rw [pv_length, comb_length _ _ _ (by
      intro v hv; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv; exact hl x hx)]),
    form_comb_S _ _ _ _ _ hl]
  unfold pv
  rw [form_add _ _ _ (by rw [pt_length, pt_length]), form_pt_pt n 6 p q a c hp hq ha,
    form_pt_pt n 6 p q b c hp hq hb]
  congr 1
  congr 1
  refine List.map_congr_left fun x hx => ?_
  rw [← (h.1 x hx).1, form_sv_pt n x q c (by rw [(h.1 x hx).1]; exact hq) hc (h.1 x hx).2]

theorem rlist_form_pt {n : Nat} {r : Vec} (hr : r ∈ rlist n) {q c c' : Nat} (hq : q < 6)
    (hc : c < n) (hc' : c' < n) : form r (pt n 6 q c) = form r (pt n 6 q c') := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
  have hl := length_of_mem_allChoices _ u (List.mem_filter.1 hu).1
  rw [← hl, form_blocks_pt n u q c (by omega) hc, form_blocks_pt n u q c' (by omega) hc']

include h in
/-- `w` is a sum of all-ones blocks exactly when `a` and `b` occur `2` or `3` times, modulo 4. -/
theorem wv_rlist_iff (hn : n % 4 = 2) (hS : S.length = 6 * (n - 2)) (hp : p < 6) (ha : a < n)
    (hb : b < n) (hab : a ≠ b) :
    wv n S p a b ∈ rlist n ↔
      (S.countP (dab p a b) % 4 = 2 ∨ S.countP (dab p a b) % 4 = 3) := by
  have hq := quad_wv h hp ha hb hab
  have e : wv n S p a b ∈ rlist n ↔
      tri (S.countP fun x => parity (S.map (dab p a b)) ^^ dab p a b x) = true := by
    constructor
    · intro hw
      have := (rlist_sub h hn _ hw).2
      rw [hq] at this
      simpa using this
    · intro ht
      exact key h hn hS (wv_mem h (by omega) hp ha hb) (by rw [hq, ht]; rfl)
  rw [e, countP_xor_not, parity_countP]
  have hm := List.countP_le_length (p := dab p a b) (l := S)
  generalize S.countP (dab p a b) = m at hm ⊢
  rw [hS] at hm ⊢
  have hK : 6 * (n - 2) % 4 = 0 := by omega
  unfold tri
  by_cases hm2 : m % 2 = 1 <;> simp [hm2] <;> omega

theorem freq_eq (S : List Str) (p c : Nat) :
    freq S p c = S.countP fun x => decide (sym x p = c) := by
  unfold freq; apply List.countP_congr; intro x _; simp

include h in
theorem form_wv_pt_same (hp : p < 6) (ha : a < n) (hb : b < n) {c : Nat}
    (hc : c < n) :
    form (wv n S p a b) (pt n 6 p c) =
      ((decide (a = c) ^^ decide (b = c)) ^^
        decide ((S.countP fun x => (parity (S.map (dab p a b)) ^^ dab p a b x) &&
          decide (sym x p = c)) % 2 = 1)) := by
  rw [form_wv_pt h hp ha hb hp hc, parity_countP]
  simp only [eq_self_iff_true, true_and]

include h in
theorem form_wv_pt_other (hp : p < 6) (ha : a < n) (hb : b < n)
    {q c : Nat} (hq : q < 6) (hqp : q ≠ p) (hc : c < n) :
    form (wv n S p a b) (pt n 6 q c) =
      decide ((S.countP fun x => (parity (S.map (dab p a b)) ^^ dab p a b x) &&
          decide (sym x q = c)) % 2 = 1) := by
  rw [form_wv_pt h hp ha hb hq hc, parity_countP]
  have : ¬ (p = q) := fun e => hqp e.symm
  simp only [this, false_and, decide_false, Bool.false_xor]

theorem decide_mod_eq {A B : Nat} (e : decide (A % 2 = 1) = decide (B % 2 = 1)) :
    A % 2 = B % 2 := by
  by_cases hA : A % 2 = 1 <;> by_cases hB : B % 2 = 1 <;> simp [hA, hB] at e <;> omega

include h in
/-- **Same label.** If `w` is a sum of all-ones blocks, then `a` and `b` occur an odd number of
times, and at every other place the symbols that occur an odd number of times among the strings with
`a` or `b` at `p` are all of them or none. -/
theorem same_label (hn : n % 4 = 2) (hn6 : 6 ≤ n) (hS : S.length = 6 * (n - 2)) (hp : p < 6)
    (ha : a < n) (hb : b < n) (hab : a ≠ b) (hw : wv n S p a b ∈ rlist n) :
    freq S p a % 2 = 1 ∧ freq S p b % 2 = 1 ∧ (freq S p a + freq S p b) % 4 = 2 ∧
      ∀ q c c', q < 6 → q ≠ p → c < n → c' < n →
        (S.countP fun x => dab p a b x && decide (sym x q = c)) % 2 =
          (S.countP fun x => dab p a b x && decide (sym x q = c')) % 2 := by
  have hm := (wv_rlist_iff h hn hS hp ha hb hab).1 hw
  rw [countP_dab hab] at hm
  have E := fun {q c c'} (hq : q < 6) (hc : c < n) (hc' : c' < n) =>
    rlist_form_pt hw (q := q) (c := c) (c' := c') hq hc hc'
  have Fs := fun {c} (hc : c < n) => form_wv_pt_same h hp ha hb (c := c) hc
  obtain ⟨d, hd3, hda, hdb⟩ := lt_three_other a b
  have hd : d < n := by omega
  have hP : parity (S.map (dab p a b)) = decide ((freq S p a + freq S p b) % 2 = 1) := by
    rw [parity_countP, countP_dab hab]
  by_cases hodd : (freq S p a + freq S p b) % 2 = 1
  · -- impossible: then every other symbol would occur an odd number of times
    exfalso
    have hPt : parity (S.map (dab p a b)) = true := by rw [hP]; simp [hodd]
    have key1 : ∀ c, c < n → c ≠ a → c ≠ b → freq S p c % 2 = 1 := by
      intro c hc hca hcb
      have e1 := E hp ha hc
      rw [Fs ha, Fs hc, hPt] at e1
      have c1 : (S.countP fun x => (true ^^ dab p a b x) && decide (sym x p = a)) = 0 :=
        List.countP_eq_zero.2 fun x _ => by
          unfold dab; by_cases e : sym x p = a <;> simp [e, hab]
      have c2 : (S.countP fun x => (true ^^ dab p a b x) && decide (sym x p = c)) = freq S p c := by
        rw [freq_eq]; apply List.countP_congr; intro x _
        unfold dab; by_cases e : sym x p = c <;> simp [e, hca, hcb]
      rw [c1, c2] at e1
      simp [hab, Ne.symm hab, hca, hcb, Ne.symm hca, Ne.symm hcb] at e1
      omega
    have hsum := sumTo_freq p n S fun x hx => by
      have := (h.1 x hx).2; exact sym_lt this (by rw [(h.1 x hx).1]; exact hp)
    have hpar := sumTo_par_except (fun c => freq S p c) a b hab n key1
    simp only [ha, hb, ite_true] at hpar
    rw [hsum] at hpar
    omega
  · have hPf : parity (S.map (dab p a b)) = false := by rw [hP]; simp [hodd]
    have c0 : (S.countP fun x => (false ^^ dab p a b x) && decide (sym x p = d)) = 0 :=
      List.countP_eq_zero.2 fun x _ => by
        unfold dab; by_cases e : sym x p = d <;> simp [e, hda, hdb]
    have oa : freq S p a % 2 = 1 := by
      have e1 := E hp ha hd
      rw [Fs ha, Fs hd, hPf, c0] at e1
      have c1 : (S.countP fun x => (false ^^ dab p a b x) && decide (sym x p = a)) = freq S p a := by
        rw [freq_eq]; apply List.countP_congr; intro x _
        unfold dab; by_cases e : sym x p = a <;> simp [e, hab]
      rw [c1] at e1
      simp [hab, Ne.symm hab, hda, hdb, Ne.symm hda, Ne.symm hdb] at e1
      omega
    have ob : freq S p b % 2 = 1 := by
      have e1 := E hp hb hd
      rw [Fs hb, Fs hd, hPf, c0] at e1
      have c1 : (S.countP fun x => (false ^^ dab p a b x) && decide (sym x p = b)) = freq S p b := by
        rw [freq_eq]; apply List.countP_congr; intro x _
        unfold dab; by_cases e : sym x p = b <;> simp [e, Ne.symm hab]
      rw [c1] at e1
      simp [hab, Ne.symm hab, hda, hdb, Ne.symm hda, Ne.symm hdb] at e1
      omega
    refine ⟨oa, ob, by omega, ?_⟩
    intro q c c' hq hqp hc hc'
    have e1 := E hq hc hc'
    rw [form_wv_pt_other h hp ha hb hq hqp hc, form_wv_pt_other h hp ha hb hq hqp hc',
      hPf] at e1
    simp only [Bool.false_xor] at e1
    exact decide_mod_eq e1
end label

/-! ## The complement of a pair of symbols -/

theorem countP_not' (f : α → Bool) (S : List α) :
    S.countP (fun x => !f x) + S.countP f = S.length := by
  induction S with
  | nil => rfl
  | cons x S ih => simp only [List.countP_cons, List.length_cons]; cases f x <;> simp <;> omega

/-- The selection of the single place `p`. -/
def one6 (p : Nat) : List Bool := (List.range 6).map fun i => decide (i = p)

theorem one6_length (p : Nat) : (one6 p).length = 6 := by simp [one6]

theorem one6_parity : ∀ p, p < 6 → parity (one6 p) = true := by decide

theorem one6_getD : ∀ p, p < 6 → ∀ q, q < 6 → (one6 p).getD q false = decide (q = p) := by decide

/-- All ones in block `p`. -/
def ep (n p : Nat) : Vec := blocks n (one6 p)

/-- Ones in block `p` except at `a` and `b`. -/
def cv (n p a b : Nat) : Vec := add (ep n p) (pv n p a b)

theorem ep_length (n p : Nat) : (ep n p).length = 6 * n := by
  rw [ep, blocks_length, one6_length]

theorem ep_blk {n : Nat} (hn : n % 2 = 0) (p : Nat) : Blk n false 6 (ep n p) := by
  have := blocks_good n hn (one6 p)
  rw [one6_length] at this
  exact good_blk.1 this

theorem form_ep_sv (n p : Nat) (hp : p < 6) (x : Str) (hx : x.length = 6) (hxn : ∀ c ∈ x, c < n) :
    form (ep n p) (sv n x) = true := by
  rw [ep, form_blocks_sv n _ x (by rw [one6_length, hx]) hxn, one6_parity p hp]

theorem form_ep_pt (n p q c : Nat) (hp : p < 6) (hq : q < 6) (hc : c < n) :
    form (ep n p) (pt n 6 q c) = decide (q = p) := by
  have := form_blocks_pt n (one6 p) q c (by rw [one6_length]; exact hq) hc
  rw [one6_length, one6_getD p hp q hq] at this
  exact this

theorem quad_ep {n : Nat} (hn : n % 4 = 2) (p : Nat) (hp : p < 6) : quad (ep n p) = true := by
  have := weight_blocks_mod n hn (one6 p)
  rw [one6_parity p hp] at this
  unfold quad ep; simp [this]

theorem form_pv_pt (n p a b q c : Nat) (hp : p < 6) (hq : q < 6) (ha : a < n) (hb : b < n) :
    form (pv n p a b) (pt n 6 q c) = (decide (p = q ∧ a = c) ^^ decide (p = q ∧ b = c)) := by
  unfold pv
  rw [form_add _ _ _ (by rw [pt_length, pt_length]), form_pt_pt n 6 p q a c hp hq ha,
    form_pt_pt n 6 p q b c hp hq hb]

theorem cv_length (n p a b : Nat) : (cv n p a b).length = 6 * n := by
  unfold cv; rw [add_length _ _ (by rw [ep_length, pv_length]), ep_length]

theorem cv_blk {n : Nat} (hn : n % 2 = 0) (p a b : Nat) (hp : p < 6) (ha : a < n) (hb : b < n) :
    Blk n false 6 (cv n p a b) := by
  have := (ep_blk hn p).add (blk_pt_pair n 6 p a b hp ha hb)
  rw [Bool.xor_false] at this
  exact this

theorem form_cv_sv (n p a b : Nat) (x : Str) (hx : x.length = 6) (hxn : ∀ c ∈ x, c < n)
    (hp : p < 6) (ha : a < n) (hb : b < n) :
    form (cv n p a b) (sv n x) = !dab p a b x := by
  unfold cv
  rw [form_add _ _ _ (by rw [ep_length, pv_length]), form_ep_sv n p hp x hx hxn,
    form_pv_sv n p a b x hx hxn hp ha hb, Bool.true_xor]
  rfl

theorem quad_cv {n : Nat} (hn : n % 4 = 2) (p a b : Nat) (hp : p < 6) (ha : a < n) (hb : b < n)
    (hab : a ≠ b) : quad (cv n p a b) = false := by
  have h1 := weight_blocks_mod n hn (one6 p)
  rw [one6_parity p hp] at h1
  simp only [ite_true] at h1
  have hw := pv_weight n p a b hp ha hb hab
  unfold cv
  rw [quad_add _ _ (by rw [ep_length, pv_length]) (by unfold ep; omega) (by rw [hw]),
    quad_ep hn p hp]
  have hq : quad (pv n p a b) = true := by unfold quad; rw [hw]; rfl
  rw [hq, form_comm]
  unfold pv
  rw [form_add _ _ _ (by rw [pt_length, pt_length]), form_comm, form_ep_pt n p p a hp hp ha,
    form_comm, form_ep_pt n p p b hp hp hb]
  simp

section comp
variable {n : Nat} {S : List Str} (h : OddSet n 6 S) {p a b : Nat}

/-- `cv` plus the strings it meets (or the others): a member of `H`. -/
def ucv (n : Nat) (S : List Str) (p a b : Nat) : Vec :=
  add (cv n p a b) (comb (6 * n) (S.map (sv n)) (tsel (S.map (sv n)) (cv n p a b)))

include h in
theorem tsel_cv (he : S.length % 2 = 0) (hp : p < 6) (ha : a < n) (hb : b < n) :
    tsel (S.map (sv n)) (cv n p a b) =
      S.map fun x => parity (S.map (dab p a b)) ^^ !dab p a b x := by
  have hf : (S.map (sv n)).map (fun x => form (cv n p a b) x) = S.map fun x => !dab p a b x := by
    rw [List.map_map]
    refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp]
    exact form_cv_sv n p a b x (h.1 x hx).1 (h.1 x hx).2 hp ha hb
  have hP : parity (S.map fun x => !dab p a b x) = parity (S.map (dab p a b)) := by
    have e : (S.map fun x => !dab p a b x) = (S.map (dab p a b)).map fun t => true ^^ t := by
      rw [List.map_map]; exact List.map_congr_left fun x _ => by simp
    rw [e, parity_map]
    have : ¬ (S.length % 2 = 1) := by omega
    simp [this]
  unfold tsel
  rw [hf, hP]
  split
  · rename_i hQ; rw [hQ, List.map_map]
    exact List.map_congr_left fun x _ => by simp only [Function.comp]; cases dab p a b x <;> rfl
  · rename_i hQ; simp only [Bool.not_eq_true] at hQ; rw [hQ]; simp

include h in
theorem ucv_mem (he : S.length % 2 = 0) (hp : p < 6) (ha : a < n) (hb : b < n) (hn : n % 2 = 0) :
    ucv n S p a b ∈ hlist n 6 (S.map (sv n)) := by
  have hA := antiE_sv h (by decide)
  have hlen : (S.map (sv n)).length % 2 = 0 := by simpa using he
  have hT : (tsel (S.map (sv n)) (cv n p a b)).length = S.length := by simp [length_tsel]
  have hc := comb_blk n 6 S _ hT h.1
  have hcv : Blk n false 6 (cv n p a b) := cv_blk hn p a b hp ha hb
  refine mem_hlist.2 ⟨InU.add (Or.inl hcv) hc, fun x hx => ?_⟩
  have hxi := (List.map_inj_left.1 (tsel_spec hA hlen (cv n p a b))) x hx
  unfold ucv
  rw [form_add _ _ _ (by rw [hcv.length, hc.length]), ← hxi, Bool.xor_self]

include h in
theorem quad_ucv (hn : n % 4 = 2) (hS : S.length % 4 = 0) (hp : p < 6) (ha : a < n) (hb : b < n)
    (hab : a ≠ b) (hm : S.countP (dab p a b) % 4 = 0) : quad (ucv n S p a b) = false := by
  have hA := antiE_sv h (by decide)
  have hev : ∀ v ∈ S.map (sv n), EvW (6 * n) v := fun v hv => (hA.1 v hv).1
  have hl : ∀ x ∈ S, (sv n x).length = 6 * n := fun x hx => by rw [sv_length, (h.1 x hx).1]
  have hP : parity (S.map (dab p a b)) = false := by
    rw [parity_countP]; simp; omega
  have hnot := countP_not' (dab p a b) S
  unfold ucv
  rw [tsel_cv h (by omega) hp ha hb, hP]
  have hc := comb_evw (6 * n) _ (S.map fun x => false ^^ !dab p a b x) hev
  have hq := quad_cv hn p a b hp ha hb hab
  have hcw : weight (cv n p a b) % 2 = 0 := by
    have h1 := weight_blocks_mod n hn (one6 p)
    rw [one6_parity p hp] at h1
    simp only [ite_true] at h1
    have hw := pv_weight n p a b hp ha hb hab
    have := weight_add (ep n p) (pv n p a b) (by rw [ep_length, pv_length])
    unfold cv ep at *; omega
  have hf : form (cv n p a b) (comb (6 * n) (S.map (sv n))
      (S.map fun x => false ^^ !dab p a b x)) = false := by
    rw [form_comm, form_comb_S _ _ _ _ _ hl]
    have : ∀ x ∈ S, ((false ^^ !dab p a b x) && form (sv n x) (cv n p a b)) = !dab p a b x := by
      intro x hx
      rw [form_comm, form_cv_sv n p a b x (h.1 x hx).1 (h.1 x hx).2 hp ha hb]
      cases dab p a b x <;> rfl
    rw [List.map_congr_left this, parity_countP]
    simp; omega
  rw [quad_add _ _ (by rw [cv_length, hc.1]) hcw hc.2, hq, hf,
    quad_combE _ hA _ (by simp), count_true_map]
  have e5 : S.countP (fun x => false ^^ !dab p a b x) = S.countP (fun x => !dab p a b x) := by
    apply List.countP_congr; intro x _; simp
  rw [e5]
  unfold tri
  simp; omega

include h in
theorem form_ucv_pt (he : S.length % 2 = 0) (hp : p < 6) (ha : a < n) (hb : b < n) {q c : Nat}
    (hq : q < 6) (hc : c < n) :
    form (ucv n S p a b) (pt n 6 q c) =
      ((decide (q = p) ^^ (decide (p = q ∧ a = c) ^^ decide (p = q ∧ b = c))) ^^
        parity (S.map fun x => (parity (S.map (dab p a b)) ^^ !dab p a b x) &&
          decide (sym x q = c))) := by
  have hl : ∀ x ∈ S, (sv n x).length = 6 * n := fun x hx => by rw [sv_length, (h.1 x hx).1]
  unfold ucv
  rw [tsel_cv h he hp ha hb, form_add _ _ _ (by rw [cv_length, comb_length _ _ _ (by
      intro v hv; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv; exact hl x hx)]),
    form_comb_S _ _ _ _ _ hl]
  unfold cv
  rw [form_add _ _ _ (by rw [ep_length, pv_length]), form_ep_pt n p q c hp hq hc,
    form_pv_pt n p a b q c hp hq ha hb]
  congr 1
  congr 1
  refine List.map_congr_left fun x hx => ?_
  rw [← (h.1 x hx).1, form_sv_pt n x q c (by rw [(h.1 x hx).1]; exact hq) hc (h.1 x hx).2]

include h in
/-- **Two symbols that together occur a multiple of 4 times.** Then every other symbol occurs an odd
number of times, and at every other place the strings without `a` or `b` at `p` show every symbol
equally often modulo 2. -/
theorem comp_lemma (hn : n % 4 = 2) (hS : S.length = 6 * (n - 2)) (hp : p < 6) (ha : a < n)
    (hb : b < n) (hab : a ≠ b) (hm : (freq S p a + freq S p b) % 4 = 0) :
    (∀ c, c < n → c ≠ a → c ≠ b → freq S p c % 2 = 1) ∧
      ∀ q c c', q < 6 → q ≠ p → c < n → c' < n →
        (S.countP fun x => !dab p a b x && decide (sym x q = c)) % 2 =
          (S.countP fun x => !dab p a b x && decide (sym x q = c')) % 2 := by
  have he : S.length % 2 = 0 := by omega
  have hS4 : S.length % 4 = 0 := by omega
  have hm' : S.countP (dab p a b) % 4 = 0 := by rw [countP_dab hab]; exact hm
  have hr : ucv n S p a b ∈ rlist n :=
    key h hn hS (ucv_mem h he hp ha hb (by omega)) (quad_ucv h hn hS4 hp ha hb hab hm')
  have hP : parity (S.map (dab p a b)) = false := by rw [parity_countP]; simp; omega
  have E := fun {q c c'} (hq : q < 6) (hc : c < n) (hc' : c' < n) =>
    rlist_form_pt hr (q := q) (c := c) (c' := c') hq hc hc'
  have F := fun {q c} (hq : q < 6) (hc : c < n) => form_ucv_pt h he hp ha hb (q := q) (c := c) hq hc
  constructor
  · intro c hc hca hcb
    have e1 := E hp ha hc
    rw [F hp ha, F hp hc, hP] at e1
    have c1 : (S.countP fun x => (false ^^ !dab p a b x) && decide (sym x p = a)) = 0 :=
      List.countP_eq_zero.2 fun x _ => by unfold dab; by_cases e : sym x p = a <;> simp [e, hab]
    have c2 : (S.countP fun x => (false ^^ !dab p a b x) && decide (sym x p = c)) =
        freq S p c := by
      rw [freq_eq]; apply List.countP_congr; intro x _
      unfold dab; by_cases e : sym x p = c <;> simp [e, hca, hcb]
    rw [parity_countP, parity_countP, c1, c2] at e1
    simp [hab, Ne.symm hab, hca, hcb, Ne.symm hca, Ne.symm hcb] at e1
    omega
  · intro q c c' hq hqp hc hc'
    have e1 := E hq hc hc'
    rw [F hq hc, F hq hc', hP] at e1
    have hpq : ¬ (p = q) := fun e => hqp e.symm
    simp only [hqp, hpq, false_and, decide_false, Bool.false_xor, parity_countP] at e1
    exact decide_mod_eq e1

end comp

/-! ## Lemma 8 -/

section lemma8
variable {n : Nat} {S : List Str} (h : OddSet n 6 S) {p : Nat}

include h in
theorem sym_lt_n {x : Str} (hx : x ∈ S) {p : Nat} (hp : p < 6) : sym x p < n :=
  sym_lt (h.1 x hx).2 (by rw [(h.1 x hx).1]; exact hp)

include h in
/-- Three symbols cannot all occur an even number of times at one place. -/
theorem even_three (hn : n % 4 = 2) (hn6 : 6 ≤ n) (hS : S.length = 6 * (n - 2)) (hp : p < 6)
    {u v w : Nat} (hu : u < n) (hv : v < n) (hw : w < n) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (eu : freq S p u % 2 = 0) (ev : freq S p v % 2 = 0) (ew : freq S p w % 2 = 0) : False := by
  by_cases h2 : (freq S p u + freq S p v) % 4 = 2
  · have hr := (wv_rlist_iff h hn hS hp hu hv huv).2 (by rw [countP_dab huv]; omega)
    have := (same_label h hn hn6 hS hp hu hv huv hr).1
    omega
  · have := (comp_lemma h hn hS hp hu hv huv (by omega)).1 w hw (Ne.symm huw) (Ne.symm hvw)
    omega

include h in
/-- A symbol of even and a symbol of odd frequency occur `1` time together, modulo 4. -/
theorem even_odd (hn : n % 4 = 2) (hn6 : 6 ≤ n) (hS : S.length = 6 * (n - 2)) (hp : p < 6)
    {u c : Nat} (hu : u < n) (hc : c < n) (huc : u ≠ c) (eu : freq S p u % 2 = 0)
    (oc : freq S p c % 2 = 1) : (freq S p u + freq S p c) % 4 = 1 := by
  apply Classical.byContradiction; intro hne
  have hr := (wv_rlist_iff h hn hS hp hu hc huc).2 (by rw [countP_dab huc]; omega)
  have := (same_label h hn hn6 hS hp hu hc huc hr).1
  omega

include h in
/-- **Lemma 8 (a)**, first part: all symbols occur an odd number of times, or all but two. -/
theorem lemma8a (hn : n % 4 = 2) (hn6 : 6 ≤ n) (hS : S.length = 6 * (n - 2)) (hp : p < 6) :
    (∀ c, c < n → freq S p c % 2 = 1) ∨
      ∃ u w, u < n ∧ w < n ∧ u ≠ w ∧ freq S p u % 2 = 0 ∧ freq S p w % 2 = 0 ∧
        ∀ c, c < n → c ≠ u → c ≠ w → freq S p c % 2 = 1 := by
  by_cases hall : ∀ c, c < n → freq S p c % 2 = 1
  · exact Or.inl hall
  · right
    have : ∃ u, u < n ∧ freq S p u % 2 = 0 := by
      apply Classical.byContradiction; intro hno; apply hall; intro c hc
      rcases Nat.mod_two_eq_zero_or_one (freq S p c) with e | e
      · exact absurd ⟨c, hc, e⟩ hno
      · exact e
    obtain ⟨u, hu, eu⟩ := this
    have hsum := sumTo_freq p n S fun x hx => sym_lt_n h hx hp
    have : ∃ w, w < n ∧ w ≠ u ∧ freq S p w % 2 = 0 := by
      apply Classical.byContradiction; intro hno
      have key1 : ∀ c, c < n → c ≠ u → c ≠ n → freq S p c % 2 = 1 := by
        intro c hc hcu _
        rcases Nat.mod_two_eq_zero_or_one (freq S p c) with e | e
        · exact absurd ⟨c, hc, hcu, e⟩ hno
        · exact e
      have hpar := sumTo_par_except (fun c => freq S p c) u n (by omega) n key1
      simp only [hu, Nat.lt_irrefl, ite_true, ite_false] at hpar
      rw [hsum, hS] at hpar
      omega
    obtain ⟨w, hw, hwu, ew⟩ := this
    refine ⟨u, w, hu, hw, Ne.symm hwu, eu, ew, fun c hc hcu hcw => ?_⟩
    apply Classical.byContradiction; intro hne
    exact even_three h hn hn6 hS hp hu hw hc (Ne.symm hwu) (Ne.symm hcu) (Ne.symm hcw) eu ew
      (by omega)

include h in
/-- **Lemma 8 (a)**, second part: next to two symbols of even frequency, all the others occur the
same number of times modulo 4. -/
theorem odd_congr (hn : n % 4 = 2) (hn6 : 6 ≤ n) (hS : S.length = 6 * (n - 2)) (hp : p < 6)
    {u a b : Nat} (hu : u < n) (ha : a < n) (hb : b < n) (hua : u ≠ a) (hub : u ≠ b)
    (eu : freq S p u % 2 = 0) (oa : freq S p a % 2 = 1) (ob : freq S p b % 2 = 1) :
    freq S p a % 4 = freq S p b % 4 := by
  have := even_odd h hn hn6 hS hp hu ha hua eu oa
  have := even_odd h hn hn6 hS hp hu hb hub eu ob
  omega

include h in
/-- **Lemma 8 (b)**: two symbols that occur an odd number of times, equally often modulo 4, show
every symbol at every other place equally often modulo 2, or all with different parities. -/
theorem lemma8b (hn : n % 4 = 2) (hn6 : 6 ≤ n) (hS : S.length = 6 * (n - 2)) (hp : p < 6)
    {a b : Nat} (ha : a < n) (hb : b < n) (hab : a ≠ b) (oa : freq S p a % 2 = 1)
    (ob : freq S p b % 2 = 1) (hc : freq S p a % 4 = freq S p b % 4) :
    ∀ q c c', q < 6 → q ≠ p → c < n → c' < n →
      (S.countP fun x => dab p a b x && decide (sym x q = c)) % 2 =
        (S.countP fun x => dab p a b x && decide (sym x q = c')) % 2 :=
  (same_label h hn hn6 hS hp ha hb hab
    ((wv_rlist_iff h hn hS hp ha hb hab).2 (by rw [countP_dab hab]; omega))).2.2.2

include h in
/-- A weak form of **Lemma 8 (c)**: at most two symbols are unused at a place. -/
theorem unused_two (hn : n % 4 = 2) (hn6 : 6 ≤ n) (hS : S.length = 6 * (n - 2)) (hp : p < 6)
    {u v w : Nat} (hu : u < n) (hv : v < n) (hw : w < n) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (eu : freq S p u = 0) (ev : freq S p v = 0) : freq S p w ≠ 0 := by
  intro ew
  exact even_three h hn hn6 hS hp hu hv hw huv huw hvw (by rw [eu]) (by rw [ev]) (by rw [ew])

end lemma8

/-! ## Lemma 8 (d) -/

/-- The number of strings with `a` at `p` and `c` at `q`. -/
def cnt2 (S : List Str) (p a q c : Nat) : Nat :=
  S.countP fun x => decide (sym x p = a) && decide (sym x q = c)

theorem cnt2_comm (S : List Str) (p a q c : Nat) : cnt2 S p a q c = cnt2 S q c p a := by
  unfold cnt2; apply List.countP_congr; intro x _; simp [Bool.and_comm]

theorem countP_dab_and {p a b : Nat} (hab : a ≠ b) (q c : Nat) (S : List Str) :
    S.countP (fun x => dab p a b x && decide (sym x q = c)) = cnt2 S p a q c + cnt2 S p b q c := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    simp only [List.countP_cons, cnt2] at *
    rw [ih]; unfold dab
    by_cases e1 : sym x p = a <;> by_cases e2 : sym x p = b <;> by_cases e3 : sym x q = c <;>
      simp [e1, e2, e3, hab, Ne.symm hab] at * <;> omega

theorem countP_ndab_and {p a b : Nat} (hab : a ≠ b) (q c : Nat) (S : List Str) :
    S.countP (fun x => !dab p a b x && decide (sym x q = c)) + cnt2 S p a q c + cnt2 S p b q c =
      freq S q c := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    rw [freq_cons]
    simp only [List.countP_cons, cnt2] at *
    rw [← ih]; unfold dab
    by_cases e1 : sym x p = a <;> by_cases e2 : sym x p = b <;> by_cases e3 : sym x q = c <;>
      simp [e1, e2, e3, hab, Ne.symm hab] at * <;> omega

/-- A string with a private symbol at `p` is the only string with that symbol there. -/
theorem private_unique {S : List Str} {x : Str} (hx : x ∈ S) {p : Nat}
    (h1 : freq S p (sym x p) = 1) {y : Str} (hy : y ∈ S) (e : sym y p = sym x p) : y = x := by
  unfold freq at h1
  rw [List.countP_eq_length_filter] at h1
  obtain ⟨z, hz⟩ := List.length_eq_one_iff.1 h1
  have h1 : x ∈ S.filter (fun w => sym w p == sym x p) := List.mem_filter.2 ⟨hx, by simp⟩
  have h2 : y ∈ S.filter (fun w => sym w p == sym x p) := List.mem_filter.2 ⟨hy, by simp [e]⟩
  rw [hz] at h1 h2
  simp at h1 h2
  rw [h1, h2]

theorem cnt2_private {S : List Str} {x : Str} (hx : x ∈ S) {p : Nat}
    (h1 : freq S p (sym x p) = 1) (q c : Nat) :
    cnt2 S p (sym x p) q c = if sym x q = c then 1 else 0 := by
  have hf : S.filter (fun w => decide (sym w p = sym x p)) = [x] := by
    rw [freq_eq, List.countP_eq_length_filter] at h1
    obtain ⟨z, hz⟩ := List.length_eq_one_iff.1 h1
    rw [hz]
    have : x ∈ S.filter (fun w => decide (sym w p = sym x p)) := List.mem_filter.2 ⟨hx, by simp⟩
    rw [hz] at this; simp at this; rw [this]
  unfold cnt2
  have e : (S.countP fun w => decide (sym w p = sym x p) && decide (sym w q = c)) =
      (S.filter fun w => decide (sym w p = sym x p)).countP fun w => decide (sym w q = c) := by
    rw [List.countP_filter]; apply List.countP_congr; intro w _
    cases decide (sym w p = sym x p) <;> cases decide (sym w q = c) <;> simp
  rw [e, hf]
  by_cases e3 : sym x q = c <;> simp [e3]

theorem sumTo_cnt2 (S : List Str) (p a q n : Nat) (hS : ∀ x ∈ S, sym x q < n) :
    sumTo (fun c => cnt2 S p a q c) n = freq S p a := by
  induction S with
  | nil => exact sumTo_zero _ n fun _ _ => rfl
  | cons x S ih =>
    have ih' := ih fun y hy => hS y (by simp [hy])
    have e1 := sumTo_add (fun c => cnt2 S p a q c)
      (fun c => if sym x p = a ∧ sym x q = c then 1 else 0) n
    have e2 := sumTo_single (fun c => if sym x p = a ∧ sym x q = c then 1 else 0) n (sym x q)
      (hS x (by simp)) fun j _ hj => by simp [Ne.symm hj]
    have e3 : sumTo (fun c => cnt2 (x :: S) p a q c) n =
        sumTo (fun c => cnt2 S p a q c + if sym x p = a ∧ sym x q = c then 1 else 0) n := by
      apply sumTo_congr; intro j _
      unfold cnt2; rw [List.countP_cons]
      by_cases e : sym x p = a <;> by_cases e' : sym x q = j <;> simp [e, e']
    rw [e3, e1, e2, ih', freq_cons]
    by_cases e : sym x p = a <;> simp [e]

theorem countP_lt_succ (E : List Nat) (k : Nat) :
    E.countP (fun e => decide (e < k)) + (if k ∈ E then 1 else 0) ≤
      E.countP (fun e => decide (e < k + 1)) := by
  induction E with
  | nil => simp
  | cons e E ih =>
    simp only [List.countP_cons, List.mem_cons]
    rcases Nat.lt_trichotomy e k with h3 | h3 | h3
    · have h4 : e < k + 1 := by omega
      have h5 : k ≠ e := by omega
      by_cases h2 : k ∈ E <;> simp [h2, h3, h4, h5] at ih ⊢ <;> omega
    · subst h3
      by_cases h2 : e ∈ E <;> simp [h2] at ih ⊢ <;> omega
    · have h4 : ¬ e < k + 1 := by omega
      have h5 : k ≠ e := by omega
      have h6 : ¬ e < k := by omega
      by_cases h2 : k ∈ E <;> simp [h2, h4, h5, h6] at ih ⊢ <;> omega

theorem countP_lt_le (E : List Nat) (k : Nat) : E.countP (fun e => decide (e < k)) ≤ E.length :=
  List.countP_le_length

/-- A sum whose terms are at least `m`, with the exceptions in `E`. -/
theorem sumTo_ge (g : Nat → Nat) (m : Nat) (E : List Nat) : ∀ k, (∀ c, c < k → c ∉ E → m ≤ g c) →
    m * k ≤ sumTo g k + m * E.countP (fun e => decide (e < k))
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := sumTo_ge g m E k fun c hc hce => hk c (by omega) hce
    have hc := countP_lt_succ E k
    simp only [sumTo]
    rw [Nat.mul_succ]
    by_cases hkE : k ∈ E
    · simp only [hkE, ite_true] at hc
      have : m * (E.countP fun e => decide (e < k)) + m ≤
          m * (E.countP fun e => decide (e < k + 1)) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left m hc
      omega
    · have := hk k (by omega) hkE
      simp only [hkE, ite_false, Nat.add_zero] at hc
      have : m * (E.countP fun e => decide (e < k)) ≤
          m * (E.countP fun e => decide (e < k + 1)) := Nat.mul_le_mul_left m hc
      omega

section lemma8d
variable {n : Nat} {S : List Str} (h : OddSet n 6 S)

include h in
/-- The counting at the end of Lemma 8 (d). -/
theorem lemma8d_core (hn10 : 10 ≤ n) (hS : S.length = 6 * (n - 2)) {p q d : Nat} (hp : p < 6)
    (hq : q < 6) (E : List Nat) (hE : E.length ≤ 3)
    (good : ∀ a, a < n → a ∉ E → ∀ c, c < n → c ≠ d → cnt2 S p a q c % 2 = 1) : False := by
  have rows : ∀ a, a < n → a ∉ E → n - 1 ≤ freq S p a := by
    intro a ha haE
    have h4 := sumTo_ge (fun c => cnt2 S p a q c) 1 [d] n fun c hc hcd => by
      have := good a ha haE c hc (by simpa using hcd); omega
    rw [sumTo_cnt2 S p a q n fun x hx => sym_lt_n h hx hq, Nat.one_mul, Nat.one_mul] at h4
    have h5 := countP_lt_le [d] n
    simp only [List.length_cons, List.length_nil] at h5
    omega
  have := sumTo_ge (fun a => freq S p a) (n - 1) E n rows
  rw [sumTo_freq p n S fun x hx => sym_lt_n h hx hp, hS] at this
  have h3 : (n - 1) * (E.countP fun e => decide (e < n)) ≤ (n - 1) * 3 :=
    Nat.mul_le_mul_left _ (Nat.le_trans (countP_lt_le E n) hE)
  have h4 : (n - 1) * 10 ≤ (n - 1) * n := Nat.mul_le_mul_left _ hn10
  omega

include h in
theorem good_same (hn : n % 4 = 2) (hn6 : 6 ≤ n) (hS : S.length = 6 * (n - 2)) {x : Str}
    (hx : x ∈ S) {p q : Nat} (hp : p < 6) (hq : q < 6) (hpq : p ≠ q)
    (h1 : freq S p (sym x p) = 1) (h2 : freq S q (sym x q) = 1) {a : Nat} (ha : a < n)
    (hab : a ≠ sym x p) (hm : (freq S p a + freq S p (sym x p)) % 4 = 2) {c : Nat} (hc : c < n)
    (hcd : c ≠ sym x q) : cnt2 S p a q c % 2 = 1 := by
  have hb := sym_lt_n h hx hp
  have hd := sym_lt_n h hx hq
  have hr := (wv_rlist_iff h hn hS hp ha hb hab).2 (by rw [countP_dab hab]; omega)
  have al0 := same_label h hn hn6 hS hp ha hb hab hr
  have al := al0.2.2.2 q c (sym x q) hq (Ne.symm hpq) hc hd
  rw [countP_dab_and hab, countP_dab_and hab, cnt2_private hx h1, cnt2_private hx h1] at al
  have : cnt2 S p a q (sym x q) = 0 := by
    rw [cnt2_comm, cnt2_private hx h2]; simp [Ne.symm hab]
  rw [this] at al
  simp [Ne.symm hcd] at al
  omega

include h in
theorem good_comp (hn : n % 4 = 2) (hS : S.length = 6 * (n - 2)) {x : Str}
    (hx : x ∈ S) {p q : Nat} (hp : p < 6) (hq : q < 6) (hpq : p ≠ q)
    (h1 : freq S p (sym x p) = 1) (h2 : freq S q (sym x q) = 1) {a : Nat} (ha : a < n)
    (hab : a ≠ sym x p) (hm : (freq S p a + freq S p (sym x p)) % 4 = 0) {c : Nat} (hc : c < n)
    (hcd : c ≠ sym x q) (oc : freq S q c % 2 = 1) : cnt2 S p a q c % 2 = 1 := by
  have hb := sym_lt_n h hx hp
  have hd := sym_lt_n h hx hq
  have al0 := comp_lemma h hn hS hp ha hb hab hm
  have al := al0.2 q c (sym x q) hq (Ne.symm hpq) hc hd
  have e1 := countP_ndab_and (p := p) hab q c S
  have e2 := countP_ndab_and (p := p) hab q (sym x q) S
  rw [cnt2_private hx h1] at e1 e2
  have : cnt2 S p a q (sym x q) = 0 := by
    rw [cnt2_comm, cnt2_private hx h2]; simp [Ne.symm hab]
  rw [this, h2] at e2
  have hqc : ¬ (sym x q = c) := fun e => hcd e.symm
  simp only [hqc, ite_false, ite_true, Nat.add_zero] at e1 e2
  omega

include h in
/-- **Lemma 8 (d)**: no string has private symbols at two different places. -/
theorem lemma8d (hn : n % 4 = 2) (hn10 : 10 ≤ n) (hS : S.length = 6 * (n - 2)) {x : Str}
    (hx : x ∈ S) {p q : Nat} (hp : p < 6) (hq : q < 6) (hpq : p ≠ q)
    (h1 : freq S p (sym x p) = 1) (h2 : freq S q (sym x q) = 1) : False := by
  have hn6 : 6 ≤ n := by omega
  have hb := sym_lt_n h hx hp
  have hd := sym_lt_n h hx hq
  rcases lemma8a h hn hn6 hS hp with allp | ⟨u, w, hu, hw, huw, eu, ew, oth⟩
  · rcases lemma8a h hn hn6 hS hq with allq | ⟨u, w, hu, hw, huw, eu, ew, oth⟩
    · -- all symbols odd at both places
      refine lemma8d_core h hn10 hS (d := sym x q) hp hq [sym x p] (by simp)
        fun a ha haE c hc hcd => ?_
      have hab : a ≠ sym x p := by simpa using haE
      have oa := allp a ha
      by_cases hm : (freq S p a + freq S p (sym x p)) % 4 = 2
      · exact good_same h hn hn6 hS hx hp hq hpq h1 h2 ha hab hm hc hcd
      · exact good_comp h hn hS hx hp hq hpq h1 h2 ha hab (by omega) hc hcd (allq c hc)
    · -- two symbols of even frequency at `q`: exchange the places
      have hdu : sym x q ≠ u := fun e => by rw [← e, h2] at eu; omega
      have hdw : sym x q ≠ w := fun e => by rw [← e, h2] at ew; omega
      refine lemma8d_core h hn10 hS (d := sym x p) hq hp [u, w, sym x q] (by simp)
        fun c hc hcE a ha hab => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hcE
      have oc := oth c hc hcE.1 hcE.2.1
      have := odd_congr h hn hn6 hS hq hu hc hd (Ne.symm hcE.1) (Ne.symm hdu) eu oc
        (by rw [h2])
      exact good_same h hn hn6 hS hx hq hp (Ne.symm hpq) h2 h1 hc hcE.2.2 (by rw [h2] at this ⊢; omega)
        ha hab
  · -- two symbols of even frequency at `p`
    have hbu : sym x p ≠ u := fun e => by rw [← e, h1] at eu; omega
    have hbw : sym x p ≠ w := fun e => by rw [← e, h1] at ew; omega
    refine lemma8d_core h hn10 hS (d := sym x q) hp hq [u, w, sym x p] (by simp)
      fun a ha haE c hc hcd => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at haE
    have oa := oth a ha haE.1 haE.2.1
    have := odd_congr h hn hn6 hS hp hu ha hb (Ne.symm haE.1) hbu.symm eu oa (by rw [h1])
    exact good_same h hn hn6 hS hx hp hq hpq h1 h2 ha haE.2.2 (by rw [h1] at this ⊢; omega) hc hcd

end lemma8d

end XorPower
