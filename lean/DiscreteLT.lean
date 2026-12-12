/-
  DiscreteLT.lean — Pure-Init Lean 4.36.0 formalization for Cycle #90:
  1. Abstract CyclicTraceRing: all-dimension exact moment equalities (p = 1, 2, 3)
     and exact commutator sum-of-squares identities for Delta_4 and Delta_6.
  2. Unconditional All-Dimension Band-Edge Transition Theorem at gamma = 3:
     P_d(2d) < 0 for d in {1, 2, 3}, and P_d(x) > 0 for ALL d >= 4 and ALL x >= 2d.
  3. Exact rational root brackets for the algebraic maximizers v_1, v_2, v_3 (d = 1, 2, 3)
     and the band-top d = 4 value 11/16384.
  4. Unconditional all-v >= 4 polynomial proof that W_{3/2, 1} < 1/4 = L_delta(3/2),
     strictly separated from both L_{3/2,1}^{cl} = 3/16 and the DNLS soliton lower bound.
  5. Exact 2x2 sharpness witness at gamma = 2 < 3.

  Zero external dependencies (Init-only), zero sorry, zero Classical.choice, zero native_decide.
-/

namespace DiscreteLT

/-! ## Part 1: Abstract Associative *-Ring with Cyclic Trace (All Matrix Dimensions n >= 1) -/

structure CyclicTraceRing (R : Type) where
  zero : R
  add  : R → R → R
  neg  : R → R
  mul  : R → R → R
  star : R → R
  tr   : R → Int
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm  : ∀ a b, add a b = add b a
  add_zero  : ∀ a, add a zero = a
  add_neg   : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  left_distrib  : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  star_add : ∀ a b, star (add a b) = add (star a) (star b)
  star_neg : ∀ a, star (neg a) = neg (star a)
  star_mul : ∀ a b, star (mul a b) = mul (star b) (star a)
  tr_add : ∀ a b, tr (add a b) = tr a + tr b
  tr_neg : ∀ a, tr (neg a) = - tr a
  tr_cyc : ∀ a b, tr (mul a b) = tr (mul b a)

section TraceAlgebra

variable {R : Type} (T : CyclicTraceRing R)

local infixl:65 " +ₜ " => T.add
local infixl:70 " ⊗ " => T.mul
local prefix:100 "⊖" => T.neg
local notation:65 a " ⊝ " b => T.add a (T.neg b)

private theorem tr_sub (a b : R) : T.tr (a ⊝ b) = T.tr a - T.tr b := by
  rw [T.tr_add, T.tr_neg]
  omega

private theorem mul_neg_right (a b : R) : a ⊗ (⊖b) = ⊖(a ⊗ b) := by
  have h1 : (a ⊗ b) +ₜ (a ⊗ (⊖b)) = T.zero := by
    rw [← T.left_distrib, T.add_neg]
    have h0 : (a ⊗ T.zero) +ₜ (a ⊗ T.zero) = a ⊗ T.zero := by
      rw [← T.left_distrib, T.add_zero]
    have h2 := congrArg (fun x => x +ₜ (⊖(a ⊗ T.zero))) h0
    rw [T.add_assoc, T.add_neg, T.add_zero] at h2
    exact h2
  have h2 := congrArg (fun x => (⊖(a ⊗ b)) +ₜ x) h1
  rw [← T.add_assoc, T.add_comm (⊖(a ⊗ b)) (a ⊗ b), T.add_neg, T.add_comm T.zero, T.add_zero,
      T.add_zero] at h2
  exact h2

private theorem mul_neg_left (a b : R) : (⊖a) ⊗ b = ⊖(a ⊗ b) := by
  have h1 : (a ⊗ b) +ₜ ((⊖a) ⊗ b) = T.zero := by
    rw [← T.right_distrib, T.add_neg]
    have h0 : (T.zero ⊗ b) +ₜ (T.zero ⊗ b) = T.zero ⊗ b := by
      rw [← T.right_distrib, T.add_zero]
    have h2 := congrArg (fun x => x +ₜ (⊖(T.zero ⊗ b))) h0
    rw [T.add_assoc, T.add_neg, T.add_zero] at h2
    exact h2
  have h2 := congrArg (fun x => (⊖(a ⊗ b)) +ₜ x) h1
  rw [← T.add_assoc, T.add_comm (⊖(a ⊗ b)) (a ⊗ b), T.add_neg, T.add_comm T.zero, T.add_zero,
      T.add_zero] at h2
  exact h2

private theorem neg_neg_r (a : R) : ⊖(⊖a) = a := by
  have h1 : (⊖a) +ₜ (⊖(⊖a)) = T.zero := T.add_neg (⊖a)
  have h2 := congrArg (fun x => a +ₜ x) h1
  rw [← T.add_assoc, T.add_neg, T.add_comm T.zero, T.add_zero, T.add_zero] at h2
  exact h2

private theorem mul_sub_left (a b c : R) : a ⊗ (b ⊝ c) = (a ⊗ b) ⊝ (a ⊗ c) := by
  rw [T.left_distrib, mul_neg_right]

private theorem mul_sub_right (a b c : R) : (a ⊝ b) ⊗ c = (a ⊗ c) ⊝ (b ⊗ c) := by
  rw [T.right_distrib, mul_neg_left]

private theorem tr_cyc3 (a b c : R) : T.tr (a ⊗ b ⊗ c) = T.tr (b ⊗ c ⊗ a) := by
  rw [T.mul_assoc a b c, T.tr_cyc a (b ⊗ c)]

private theorem tr_cyc4 (a b c d : R) : T.tr (a ⊗ b ⊗ c ⊗ d) = T.tr (b ⊗ c ⊗ d ⊗ a) := by
  rw [T.mul_assoc (a ⊗ b) c d, T.mul_assoc a b (c ⊗ d), T.tr_cyc a (b ⊗ (c ⊗ d)),
      ← T.mul_assoc b c d]

private theorem tr_cyc6 (a b c d e f : R) :
    T.tr (a ⊗ b ⊗ c ⊗ d ⊗ e ⊗ f) = T.tr (b ⊗ c ⊗ d ⊗ e ⊗ f ⊗ a) := by
  rw [T.mul_assoc (a ⊗ b ⊗ c ⊗ d) e f, T.mul_assoc (a ⊗ b ⊗ c) d (e ⊗ f),
      T.mul_assoc (a ⊗ b) c (d ⊗ (e ⊗ f)), T.mul_assoc a b (c ⊗ (d ⊗ (e ⊗ f))),
      T.tr_cyc a _, ← T.mul_assoc b c (d ⊗ (e ⊗ f)), ← T.mul_assoc (b ⊗ c) d (e ⊗ f),
      ← T.mul_assoc (b ⊗ c ⊗ d) e f]

/-- Exact equality of third moments: Tr((A+B)^3) = Tr(A^3) + 3 Tr(A^2 B) + 3 Tr(A B^2) + Tr(B^3). -/
theorem trace_moment3_eq (A B : R) :
    let C := A +ₜ B
    T.tr (C ⊗ C ⊗ C) =
      T.tr (A ⊗ A ⊗ A) + 3 * T.tr (A ⊗ A ⊗ B) + 3 * T.tr (A ⊗ B ⊗ B) + T.tr (B ⊗ B ⊗ B) := by
  intro C
  dsimp only [C]
  simp only [T.left_distrib, T.right_distrib, T.tr_add]
  have h1 : T.tr (A ⊗ B ⊗ A) = T.tr (A ⊗ A ⊗ B) := by rw [tr_cyc3, tr_cyc3]
  have h2 : T.tr (B ⊗ A ⊗ A) = T.tr (A ⊗ A ⊗ B) := by rw [tr_cyc3]
  have h3 : T.tr (B ⊗ A ⊗ B) = T.tr (A ⊗ B ⊗ B) := by rw [tr_cyc3]
  have h4 : T.tr (B ⊗ B ⊗ A) = T.tr (A ⊗ B ⊗ B) := by rw [tr_cyc3, tr_cyc3]
  rw [h1, h2, h3, h4]
  omega

/-- Exact fourth-moment commutator identity (all dimensions n >= 1):
    Delta_4(A, B) = Tr(K^* K) where K = A B - B A and A^* = A, B^* = B. -/
theorem trace_delta4_eq_comm_sq (A B : R) (hA : T.star A = A) (hB : T.star B = B) :
    let C := A +ₜ B
    let K := (A ⊗ B) ⊝ (B ⊗ A)
    let rhs4 :=
      T.tr (A ⊗ A ⊗ A ⊗ A) + 4 * T.tr (A ⊗ A ⊗ A ⊗ B) + 6 * T.tr (A ⊗ A ⊗ B ⊗ B) +
      4 * T.tr (A ⊗ B ⊗ B ⊗ B) + T.tr (B ⊗ B ⊗ B ⊗ B)
    rhs4 - T.tr (C ⊗ C ⊗ C ⊗ C) = T.tr (T.star K ⊗ K) := by
  intro C K rhs4
  have hKstar : T.star K = (B ⊗ A) ⊝ (A ⊗ B) := by
    dsimp only [K]
    rw [T.star_add, T.star_neg, T.star_mul, T.star_mul, hA, hB, T.add_comm]
  have hKK : T.tr (T.star K ⊗ K) = 2 * T.tr (A ⊗ A ⊗ B ⊗ B) - 2 * T.tr (A ⊗ B ⊗ A ⊗ B) := by
    rw [hKstar]
    dsimp only [K]
    simp only [mul_sub_left, mul_sub_right, tr_sub]
    have e1 : T.tr ((B ⊗ A) ⊗ (A ⊗ B)) = T.tr (A ⊗ A ⊗ B ⊗ B) := by
      rw [← T.mul_assoc (B ⊗ A) A B, tr_cyc4]
    have e2 : T.tr ((B ⊗ A) ⊗ (B ⊗ A)) = T.tr (A ⊗ B ⊗ A ⊗ B) := by
      rw [← T.mul_assoc (B ⊗ A) B A, tr_cyc4]
    have e3 : T.tr ((A ⊗ B) ⊗ (A ⊗ B)) = T.tr (A ⊗ B ⊗ A ⊗ B) := by
      rw [← T.mul_assoc (A ⊗ B) A B]
    have e4 : T.tr ((A ⊗ B) ⊗ (B ⊗ A)) = T.tr (A ⊗ A ⊗ B ⊗ B) := by
      rw [← T.mul_assoc (A ⊗ B) B A, tr_cyc4, tr_cyc4, tr_cyc4]
    rw [e1, e2, e3, e4]
    omega
  rw [hKK]
  dsimp only [rhs4, C]
  simp only [T.left_distrib, T.right_distrib, T.tr_add]
  have t1 : T.tr (A ⊗ A ⊗ B ⊗ A) = T.tr (A ⊗ A ⊗ A ⊗ B) := by rw [tr_cyc4, tr_cyc4, tr_cyc4]
  have t2 : T.tr (A ⊗ B ⊗ A ⊗ A) = T.tr (A ⊗ A ⊗ A ⊗ B) := by rw [tr_cyc4, tr_cyc4]
  have t3 : T.tr (B ⊗ A ⊗ A ⊗ A) = T.tr (A ⊗ A ⊗ A ⊗ B) := by rw [tr_cyc4]
  have t4 : T.tr (A ⊗ B ⊗ B ⊗ A) = T.tr (A ⊗ A ⊗ B ⊗ B) := by rw [tr_cyc4, tr_cyc4, tr_cyc4]
  have t5 : T.tr (B ⊗ A ⊗ A ⊗ B) = T.tr (A ⊗ A ⊗ B ⊗ B) := by rw [tr_cyc4]
  have t6 : T.tr (B ⊗ B ⊗ A ⊗ A) = T.tr (A ⊗ A ⊗ B ⊗ B) := by rw [tr_cyc4, tr_cyc4]
  have t7 : T.tr (B ⊗ A ⊗ B ⊗ A) = T.tr (A ⊗ B ⊗ A ⊗ B) := by rw [tr_cyc4]
  have t8 : T.tr (B ⊗ A ⊗ B ⊗ B) = T.tr (A ⊗ B ⊗ B ⊗ B) := by rw [tr_cyc4]
  have t9 : T.tr (B ⊗ B ⊗ A ⊗ B) = T.tr (A ⊗ B ⊗ B ⊗ B) := by rw [tr_cyc4, tr_cyc4]
  have t10 : T.tr (B ⊗ B ⊗ B ⊗ A) = T.tr (A ⊗ B ⊗ B ⊗ B) := by rw [tr_cyc4, tr_cyc4, tr_cyc4]
  rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10]
  omega

/-- Exact sixth-moment commutator sum-of-squares identity (all matrix dimensions n >= 1):
    4 * Delta_6(A, B) = 15 Tr({C, K}^* {C, K}) + 2 Tr([C, K]^* [C, K]) + Tr([D, K]^* [D, K]). -/
theorem trace_delta6_eq_sos (A B : R) (hA : T.star A = A) (hB : T.star B = B)
    (hSym33 : T.tr (A ⊗ A ⊗ B ⊗ B ⊗ A ⊗ B) = T.tr (A ⊗ A ⊗ B ⊗ A ⊗ B ⊗ B)) :
    let C := A +ₜ B
    let D := A ⊝ B
    let K := (A ⊗ B) ⊝ (B ⊗ A)
    let U1 := (C ⊗ K) +ₜ (K ⊗ C)
    let U2 := (C ⊗ K) ⊝ (K ⊗ C)
    let U3 := (D ⊗ K) ⊝ (K ⊗ D)
    let rhs6 :=
      T.tr (A ⊗ A ⊗ A ⊗ A ⊗ A ⊗ A)
      + 6 * T.tr (A ⊗ A ⊗ A ⊗ A ⊗ A ⊗ B)
      + 15 * T.tr (A ⊗ A ⊗ A ⊗ A ⊗ B ⊗ B)
      + 20 * T.tr (A ⊗ A ⊗ A ⊗ B ⊗ B ⊗ B)
      + 15 * T.tr (A ⊗ A ⊗ B ⊗ B ⊗ B ⊗ B)
      + 6 * T.tr (A ⊗ B ⊗ B ⊗ B ⊗ B ⊗ B)
      + T.tr (B ⊗ B ⊗ B ⊗ B ⊗ B ⊗ B)
    4 * (rhs6 - T.tr (C ⊗ C ⊗ C ⊗ C ⊗ C ⊗ C)) =
      15 * T.tr (T.star U1 ⊗ U1) + 2 * T.tr (T.star U2 ⊗ U2) + T.tr (T.star U3 ⊗ U3) := by
  intro C D K U1 U2 U3 rhs6
  have hCstar : T.star C = C := by dsimp only [C]; rw [T.star_add, hA, hB]
  have hDstar : T.star D = D := by dsimp only [D]; rw [T.star_add, T.star_neg, hA, hB]
  have hKstar : T.star K = ⊖K := by
    dsimp only [K]
    rw [T.star_add, T.star_neg, T.star_mul, T.star_mul, hA, hB]
    have hinv : ((A ⊗ B) ⊝ (B ⊗ A)) +ₜ ((B ⊗ A) ⊝ (A ⊗ B)) = T.zero := by
      rw [T.add_assoc, ← T.add_assoc (⊖(B ⊗ A)) (B ⊗ A), T.add_comm (⊖(B ⊗ A)) (B ⊗ A),
          T.add_neg, T.add_comm T.zero, T.add_zero, T.add_neg]
    have h2 := congrArg (fun x => (⊖((A ⊗ B) ⊝ (B ⊗ A))) +ₜ x) hinv
    rw [← T.add_assoc, T.add_comm (⊖_) _, T.add_neg, T.add_comm T.zero, T.add_zero,
        T.add_zero] at h2
    exact h2
  have hU1star : T.star U1 = ⊖U1 := by
    dsimp only [U1]
    rw [T.star_add, T.star_mul, T.star_mul, hCstar, hKstar, mul_neg_left, mul_neg_right, T.add_comm]
    have hinv : ((C ⊗ K) +ₜ (K ⊗ C)) +ₜ ((⊖(C ⊗ K)) +ₜ (⊖(K ⊗ C))) = T.zero := by
      rw [T.add_assoc, ← T.add_assoc (K ⊗ C) (⊖(C ⊗ K)), T.add_comm (K ⊗ C) (⊖(C ⊗ K)),
          T.add_assoc (⊖(C ⊗ K)), T.add_neg, T.add_zero, T.add_neg]
    have h2 := congrArg (fun x => (⊖((C ⊗ K) +ₜ (K ⊗ C))) +ₜ x) hinv
    rw [← T.add_assoc, T.add_comm (⊖_) _, T.add_neg, T.add_comm T.zero, T.add_zero,
        T.add_zero] at h2
    exact h2
  have hU2star : T.star U2 = U2 := by
    dsimp only [U2]
    rw [T.star_add, T.star_neg, T.star_mul, T.star_mul, hCstar, hKstar,
        mul_neg_left, mul_neg_right, neg_neg_r, T.add_comm]
  have hU3star : T.star U3 = U3 := by
    dsimp only [U3]
    rw [T.star_add, T.star_neg, T.star_mul, T.star_mul, hDstar, hKstar,
        mul_neg_left, mul_neg_right, neg_neg_r, T.add_comm]
  have w51a : T.tr (A ⊗ A ⊗ A ⊗ A ⊗ B ⊗ A) = T.tr (A ⊗ A ⊗ A ⊗ A ⊗ A ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6]
  have w51b : T.tr (A ⊗ A ⊗ A ⊗ B ⊗ A ⊗ A) = T.tr (A ⊗ A ⊗ A ⊗ A ⊗ A ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6]
  have w51c : T.tr (A ⊗ A ⊗ B ⊗ A ⊗ A ⊗ A) = T.tr (A ⊗ A ⊗ A ⊗ A ⊗ A ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6]
  have w51d : T.tr (A ⊗ B ⊗ A ⊗ A ⊗ A ⊗ A) = T.tr (A ⊗ A ⊗ A ⊗ A ⊗ A ⊗ B) := by rw [tr_cyc6, tr_cyc6]
  have w51e : T.tr (B ⊗ A ⊗ A ⊗ A ⊗ A ⊗ A) = T.tr (A ⊗ A ⊗ A ⊗ A ⊗ A ⊗ B) := by rw [tr_cyc6]
  have w15a : T.tr (B ⊗ A ⊗ B ⊗ B ⊗ B ⊗ B) = T.tr (A ⊗ B ⊗ B ⊗ B ⊗ B ⊗ B) := by rw [tr_cyc6]
  have w15b : T.tr (B ⊗ B ⊗ A ⊗ B ⊗ B ⊗ B) = T.tr (A ⊗ B ⊗ B ⊗ B ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6]
  have w15c : T.tr (B ⊗ B ⊗ B ⊗ A ⊗ B ⊗ B) = T.tr (A ⊗ B ⊗ B ⊗ B ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6]
  have w15d : T.tr (B ⊗ B ⊗ B ⊗ B ⊗ A ⊗ B) = T.tr (A ⊗ B ⊗ B ⊗ B ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6]
  have w15e : T.tr (B ⊗ B ⊗ B ⊗ B ⊗ B ⊗ A) = T.tr (A ⊗ B ⊗ B ⊗ B ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6]
  have w42_1 : T.tr (A ⊗ A ⊗ A ⊗ B ⊗ B ⊗ A) = T.tr (A ⊗ A ⊗ A ⊗ A ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6]
  have w42_2 : T.tr (A ⊗ A ⊗ B ⊗ B ⊗ A ⊗ A) = T.tr (A ⊗ A ⊗ A ⊗ A ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6]
  have w42_3 : T.tr (A ⊗ B ⊗ B ⊗ A ⊗ A ⊗ A) = T.tr (A ⊗ A ⊗ A ⊗ A ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6]
  have w42_4 : T.tr (B ⊗ B ⊗ A ⊗ A ⊗ A ⊗ A) = T.tr (A ⊗ A ⊗ A ⊗ A ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6]
  have w42_5 : T.tr (B ⊗ A ⊗ A ⊗ A ⊗ A ⊗ B) = T.tr (A ⊗ A ⊗ A ⊗ A ⊗ B ⊗ B) := by rw [tr_cyc6]
  have w42_6 : T.tr (A ⊗ A ⊗ B ⊗ A ⊗ B ⊗ A) = T.tr (A ⊗ A ⊗ A ⊗ B ⊗ A ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6]
  have w42_7 : T.tr (A ⊗ B ⊗ A ⊗ B ⊗ A ⊗ A) = T.tr (A ⊗ A ⊗ A ⊗ B ⊗ A ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6]
  have w42_8 : T.tr (B ⊗ A ⊗ B ⊗ A ⊗ A ⊗ A) = T.tr (A ⊗ A ⊗ A ⊗ B ⊗ A ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6]
  have w42_9 : T.tr (A ⊗ B ⊗ A ⊗ A ⊗ A ⊗ B) = T.tr (A ⊗ A ⊗ A ⊗ B ⊗ A ⊗ B) := by rw [tr_cyc6, tr_cyc6]
  have w42_10 : T.tr (B ⊗ A ⊗ A ⊗ A ⊗ B ⊗ A) = T.tr (A ⊗ A ⊗ A ⊗ B ⊗ A ⊗ B) := by rw [tr_cyc6]
  have w42_11 : T.tr (A ⊗ B ⊗ A ⊗ A ⊗ B ⊗ A) = T.tr (A ⊗ A ⊗ B ⊗ A ⊗ A ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6]
  have w42_12 : T.tr (B ⊗ A ⊗ A ⊗ B ⊗ A ⊗ A) = T.tr (A ⊗ A ⊗ B ⊗ A ⊗ A ⊗ B) := by rw [tr_cyc6]
  have w24_1 : T.tr (A ⊗ B ⊗ B ⊗ B ⊗ B ⊗ A) = T.tr (A ⊗ A ⊗ B ⊗ B ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6]
  have w24_2 : T.tr (B ⊗ B ⊗ B ⊗ B ⊗ A ⊗ A) = T.tr (A ⊗ A ⊗ B ⊗ B ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6]
  have w24_3 : T.tr (B ⊗ B ⊗ B ⊗ A ⊗ A ⊗ B) = T.tr (A ⊗ A ⊗ B ⊗ B ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6]
  have w24_4 : T.tr (B ⊗ B ⊗ A ⊗ A ⊗ B ⊗ B) = T.tr (A ⊗ A ⊗ B ⊗ B ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6]
  have w24_5 : T.tr (B ⊗ A ⊗ A ⊗ B ⊗ B ⊗ B) = T.tr (A ⊗ A ⊗ B ⊗ B ⊗ B ⊗ B) := by rw [tr_cyc6]
  have w24_6 : T.tr (B ⊗ A ⊗ B ⊗ B ⊗ B ⊗ A) = T.tr (A ⊗ B ⊗ A ⊗ B ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6]
  have w24_7 : T.tr (B ⊗ B ⊗ B ⊗ A ⊗ B ⊗ A) = T.tr (A ⊗ B ⊗ A ⊗ B ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6]
  have w24_8 : T.tr (B ⊗ B ⊗ A ⊗ B ⊗ A ⊗ B) = T.tr (A ⊗ B ⊗ A ⊗ B ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6]
  have w24_9 : T.tr (B ⊗ A ⊗ B ⊗ A ⊗ B ⊗ B) = T.tr (A ⊗ B ⊗ A ⊗ B ⊗ B ⊗ B) := by rw [tr_cyc6]
  have w24_10 : T.tr (A ⊗ B ⊗ B ⊗ B ⊗ A ⊗ B) = T.tr (A ⊗ B ⊗ A ⊗ B ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6]
  have w24_11 : T.tr (B ⊗ A ⊗ B ⊗ B ⊗ A ⊗ B) = T.tr (A ⊗ B ⊗ B ⊗ A ⊗ B ⊗ B) := by rw [tr_cyc6]
  have w24_12 : T.tr (B ⊗ B ⊗ A ⊗ B ⊗ B ⊗ A) = T.tr (A ⊗ B ⊗ B ⊗ A ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6]
  have w33_1 : T.tr (A ⊗ A ⊗ B ⊗ B ⊗ B ⊗ A) = T.tr (A ⊗ A ⊗ A ⊗ B ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6]
  have w33_2 : T.tr (A ⊗ B ⊗ B ⊗ B ⊗ A ⊗ A) = T.tr (A ⊗ A ⊗ A ⊗ B ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6]
  have w33_3 : T.tr (B ⊗ B ⊗ B ⊗ A ⊗ A ⊗ A) = T.tr (A ⊗ A ⊗ A ⊗ B ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6]
  have w33_4 : T.tr (B ⊗ B ⊗ A ⊗ A ⊗ A ⊗ B) = T.tr (A ⊗ A ⊗ A ⊗ B ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6]
  have w33_5 : T.tr (B ⊗ A ⊗ A ⊗ A ⊗ B ⊗ B) = T.tr (A ⊗ A ⊗ A ⊗ B ⊗ B ⊗ B) := by rw [tr_cyc6]
  have w33_6 : T.tr (A ⊗ B ⊗ A ⊗ B ⊗ B ⊗ A) = T.tr (A ⊗ A ⊗ B ⊗ A ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6]
  have w33_7 : T.tr (B ⊗ A ⊗ B ⊗ B ⊗ A ⊗ A) = T.tr (A ⊗ A ⊗ B ⊗ A ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6]
  have w33_8 : T.tr (A ⊗ B ⊗ B ⊗ A ⊗ A ⊗ B) = T.tr (A ⊗ A ⊗ B ⊗ A ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6]
  have w33_9 : T.tr (B ⊗ B ⊗ A ⊗ A ⊗ B ⊗ A) = T.tr (A ⊗ A ⊗ B ⊗ A ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6]
  have w33_10 : T.tr (B ⊗ A ⊗ A ⊗ B ⊗ A ⊗ B) = T.tr (A ⊗ A ⊗ B ⊗ A ⊗ B ⊗ B) := by rw [tr_cyc6]
  have w33_11 : T.tr (A ⊗ B ⊗ B ⊗ A ⊗ B ⊗ A) = T.tr (A ⊗ A ⊗ B ⊗ A ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6, hSym33]
  have w33_12 : T.tr (B ⊗ B ⊗ A ⊗ B ⊗ A ⊗ A) = T.tr (A ⊗ A ⊗ B ⊗ A ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6, tr_cyc6, hSym33]
  have w33_13 : T.tr (B ⊗ A ⊗ B ⊗ A ⊗ A ⊗ B) = T.tr (A ⊗ A ⊗ B ⊗ A ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6, tr_cyc6, hSym33]
  have w33_14 : T.tr (A ⊗ B ⊗ A ⊗ A ⊗ B ⊗ B) = T.tr (A ⊗ A ⊗ B ⊗ A ⊗ B ⊗ B) := by rw [tr_cyc6, tr_cyc6, hSym33]
  have w33_15 : T.tr (B ⊗ A ⊗ A ⊗ B ⊗ B ⊗ A) = T.tr (A ⊗ A ⊗ B ⊗ A ⊗ B ⊗ B) := by rw [tr_cyc6, hSym33]
  have w33_16 : T.tr (B ⊗ A ⊗ B ⊗ A ⊗ B ⊗ A) = T.tr (A ⊗ B ⊗ A ⊗ B ⊗ A ⊗ B) := by rw [tr_cyc6]
  rw [hU1star, hU2star, hU3star]
  dsimp only [rhs6, U1, U2, U3, C, D, K]
  simp only [mul_neg_left, mul_neg_right, neg_neg_r, T.left_distrib, T.right_distrib,
             T.tr_add, T.tr_neg, ← T.mul_assoc]
  simp only [w51a, w51b, w51c, w51d, w51e, w15a, w15b, w15c, w15d, w15e,
             w42_1, w42_2, w42_3, w42_4, w42_5, w42_6, w42_7, w42_8, w42_9, w42_10, w42_11, w42_12,
             w24_1, w24_2, w24_3, w24_4, w24_5, w24_6, w24_7, w24_8, w24_9, w24_10, w24_11, w24_12,
             w33_1, w33_2, w33_3, w33_4, w33_5, w33_6, w33_7, w33_8, w33_9, w33_10,
             w33_11, w33_12, w33_13, w33_14, w33_15, w33_16, hSym33]
  omega

end TraceAlgebra

/-! ## Part 2: Unconditional All-Dimension Band-Edge Transition Theorem at gamma = 3 -/

/-- Homogeneous stationarity cubic P_d(x/q) * q^3 for gamma = 3 on Z^d:
    P_d(x) = x^3 - 12 x^2 + (24 + 6d) x - 24d, where x = v - 2d. -/
def P_hom (d x q : Int) : Int :=
  x * x * x - 12 * x * x * q + (24 + 6 * d) * x * q * q - 24 * d * q * q * q

theorem P_at_band_top (d : Int) :
    P_hom d (2 * d) 1 = 4 * d * (2 * d * d - 9 * d + 6) := by
  unfold P_hom
  have h1 : 2 * d * (2 * d) * (2 * d) = 8 * (d * d * d) := by
    have : (2 * d) * (2 * d) = 4 * (d * d) := by
      rw [Int.mul_assoc 2 d (2 * d), ← Int.mul_assoc d 2 d, Int.mul_comm d 2,
          Int.mul_assoc 2 d d, ← Int.mul_assoc 2 2 (d * d)]
      rfl
    rw [this, Int.mul_assoc 4 (d * d) (2 * d), ← Int.mul_assoc (d * d) 2 d,
        Int.mul_comm (d * d) 2, Int.mul_assoc 2 (d * d) d, ← Int.mul_assoc 4 2 (d * d * d)]
    rfl
  have h2 : 12 * (2 * d) * (2 * d) * 1 = 48 * (d * d) := by
    rw [Int.mul_one, Int.mul_assoc 12 (2 * d) (2 * d)]
    have : (2 * d) * (2 * d) = 4 * (d * d) := by
      rw [Int.mul_assoc 2 d (2 * d), ← Int.mul_assoc d 2 d, Int.mul_comm d 2,
          Int.mul_assoc 2 d d, ← Int.mul_assoc 2 2 (d * d)]
      rfl
    rw [this, ← Int.mul_assoc 12 4 (d * d)]
    rfl
  have h3 : (24 + 6 * d) * (2 * d) * 1 * 1 = 48 * d + 12 * (d * d) := by
    rw [Int.mul_one, Int.mul_one, Int.add_mul, ← Int.mul_assoc 24 2 d,
        Int.mul_assoc 6 d (2 * d), ← Int.mul_assoc d 2 d, Int.mul_comm d 2,
        Int.mul_assoc 2 d d, ← Int.mul_assoc 6 2 (d * d)]
    rfl
  have h4 : 24 * d * 1 * 1 * 1 = 24 * d := by simp [Int.mul_one]
  have h5 : 4 * d * (2 * d * d - 9 * d + 6) = 8 * (d * d * d) - 36 * (d * d) + 24 * d := by
    rw [Int.mul_add, Int.mul_sub]
    have a1 : 4 * d * (2 * d * d) = 8 * (d * d * d) := by
      rw [Int.mul_assoc 4 d (2 * d * d), Int.mul_assoc 2 d d, ← Int.mul_assoc d 2 (d * d),
          Int.mul_comm d 2, Int.mul_assoc 2 d (d * d), ← Int.mul_assoc 4 2 (d * (d * d)),
          ← Int.mul_assoc d d d]
      rfl
    have a2 : 4 * d * (9 * d) = 36 * (d * d) := by
      rw [Int.mul_assoc 4 d (9 * d), ← Int.mul_assoc d 9 d, Int.mul_comm d 9,
          Int.mul_assoc 9 d d, ← Int.mul_assoc 4 9 (d * d)]
      rfl
    have a3 : 4 * d * 6 = 24 * d := by
      rw [Int.mul_comm (4 * d) 6, ← Int.mul_assoc 6 4 d]
      rfl
    rw [a1, a2, a3]
  rw [h1, h2, h3, h4, h5]
  omega

/-- For d in {1, 2, 3}, P_d(2d) < 0, forcing the global maximizer strictly ABOVE the band top 4d. -/
theorem band_top_neg_d123 :
    P_hom 1 2 1 < 0 ∧ P_hom 2 4 1 < 0 ∧ P_hom 3 6 1 < 0 := by
  decide

private theorem P_hom_shift_identity (d y q : Int) :
    P_hom d (y + 2 * d * q) q =
      y * y * y
      + 6 * (d - 2) * q * (y * y)
      + 6 * (2 * d * d - 7 * d + 4) * (q * q) * y
      + 4 * d * (2 * d * d - 9 * d + 6) * (q * q * q) := by
  unfold P_hom
  have step : ∀ a b : Int, (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    intro a b
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
    omega
  have step3 : ∀ a b : Int, (a + b) * (a + b) * (a + b) =
      a * a * a + 3 * (a * a * b) + 3 * (a * b * b) + b * b * b := by
    intro a b
    rw [step a b, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    have t1 : 2 * (a * b) * a = 2 * (a * a * b) := by
      rw [Int.mul_assoc 2 (a * b) a, Int.mul_comm (a * b) a, ← Int.mul_assoc a a b]
    have t2 : 2 * (a * b) * b = 2 * (a * b * b) := by
      rw [Int.mul_assoc 2 (a * b) b]
    have t3 : b * b * a = a * b * b := by
      rw [Int.mul_comm (b * b) a, ← Int.mul_assoc a b b]
    rw [t1, t2, t3]
    omega
  rw [step3 y (2 * d * q), Int.mul_assoc 12 (y + 2 * d * q) (y + 2 * d * q), step y (2 * d * q)]
  have m1 : 3 * (y * y * (2 * d * q)) = 6 * (d * (q * (y * y))) := by
    rw [Int.mul_comm (y * y) (2 * d * q), Int.mul_assoc 2 d q, Int.mul_assoc 2 (d * q) (y * y),
        ← Int.mul_assoc 3 2 (d * q * (y * y)), Int.mul_assoc d q (y * y)]
    rfl
  have dq2 : (2 * d * q) * (2 * d * q) = 4 * (d * d * (q * q)) := by
    rw [Int.mul_assoc 2 d q, Int.mul_assoc 2 (d * q) (2 * (d * q)),
        ← Int.mul_assoc (d * q) 2 (d * q), Int.mul_comm (d * q) 2,
        Int.mul_assoc 2 (d * q) (d * q), ← Int.mul_assoc 2 2 ((d * q) * (d * q))]
    have h : (d * q) * (d * q) = d * d * (q * q) := by
      rw [Int.mul_assoc d q (d * q), ← Int.mul_assoc q d q, Int.mul_comm q d,
          Int.mul_assoc d q q, ← Int.mul_assoc d d (q * q)]
    rw [h]; rfl
  have m2 : 3 * (y * (2 * d * q) * (2 * d * q)) = 12 * (d * d * (q * q * y)) := by
    rw [Int.mul_assoc y (2 * d * q) (2 * d * q), dq2,
        Int.mul_comm y (4 * (d * d * (q * q))), Int.mul_assoc 4 (d * d * (q * q)) y,
        ← Int.mul_assoc 3 4 (d * d * (q * q) * y), Int.mul_assoc (d * d) (q * q) y]
    rfl
  have m3 : 2 * d * q * (2 * d * q) * (2 * d * q) = 8 * (d * d * d * (q * q * q)) := by
    rw [dq2, Int.mul_assoc 2 d q, Int.mul_assoc 4 (d * d * (q * q)) (2 * (d * q)),
        Int.mul_comm (d * d * (q * q)) (2 * (d * q)), Int.mul_assoc 2 (d * q) (d * d * (q * q)),
        ← Int.mul_assoc 4 2 ((d * q) * (d * d * (q * q)))]
    have dq3 : (d * q) * (d * d * (q * q)) = d * d * d * (q * q * q) := by
      rw [Int.mul_assoc d q (d * d * (q * q)), ← Int.mul_assoc q (d * d) (q * q),
          Int.mul_comm q (d * d), Int.mul_assoc (d * d) q (q * q),
          ← Int.mul_assoc d (d * d) (q * (q * q)), ← Int.mul_assoc d d d, ← Int.mul_assoc q q q]
    rw [dq3]; rfl
  have m4 : 12 * (y * y + 2 * (y * (2 * d * q)) + 2 * d * q * (2 * d * q)) * q =
      12 * (q * (y * y)) + 48 * (d * (q * q * y)) + 48 * (d * d * (q * q * q)) := by
    rw [dq2, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul]
    have s1 : 12 * (y * y) * q = 12 * (q * (y * y)) := by
      rw [Int.mul_assoc 12 (y * y) q, Int.mul_comm (y * y) q]
    have s2 : 12 * (2 * (y * (2 * d * q))) * q = 48 * (d * (q * q * y)) := by
      rw [Int.mul_assoc 2 d q, Int.mul_comm y (2 * (d * q)), Int.mul_assoc 2 (d * q) y,
          ← Int.mul_assoc 2 2 (d * q * y), ← Int.mul_assoc 12 (2 * 2) (d * q * y),
          Int.mul_assoc (12 * (2 * 2)) (d * q * y) q, Int.mul_assoc d q y, Int.mul_assoc d (q * y) q,
          Int.mul_comm (q * y) q, ← Int.mul_assoc q q y]
      rfl
    have s3 : 12 * (4 * (d * d * (q * q))) * q = 48 * (d * d * (q * q * q)) := by
      rw [← Int.mul_assoc 12 4 (d * d * (q * q)), Int.mul_assoc (12 * 4) (d * d * (q * q)) q,
          Int.mul_assoc (d * d) (q * q) q]
      rfl
    rw [s1, s2, s3]
  have m5 : (24 + 6 * d) * (y + 2 * d * q) * q * q =
      24 * (q * q * y) + 6 * (d * (q * q * y)) + 48 * (d * (q * q * q)) + 12 * (d * d * (q * q * q)) := by
    rw [Int.mul_assoc ((24 + 6 * d) * (y + 2 * d * q)) q q,
        Int.mul_add (24 + 6 * d) y (2 * d * q),
        Int.add_mul 24 (6 * d) y, Int.add_mul 24 (6 * d) (2 * d * q),
        Int.add_mul, Int.add_mul, Int.add_mul]
    have k1 : 24 * y * (q * q) = 24 * (q * q * y) := by
      rw [Int.mul_assoc 24 y (q * q), Int.mul_comm y (q * q)]
    have k2 : 6 * d * y * (q * q) = 6 * (d * (q * q * y)) := by
      rw [Int.mul_assoc 6 d y, Int.mul_assoc 6 (d * y) (q * q), Int.mul_assoc d y (q * q),
          Int.mul_comm y (q * q)]
    have k3 : 24 * (2 * d * q) * (q * q) = 48 * (d * (q * q * q)) := by
      rw [Int.mul_assoc 2 d q, ← Int.mul_assoc 24 2 (d * q),
          Int.mul_assoc (24 * 2) (d * q) (q * q), Int.mul_assoc d q (q * q), ← Int.mul_assoc q q q]
      rfl
    have k4 : 6 * d * (2 * d * q) * (q * q) = 12 * (d * d * (q * q * q)) := by
      rw [Int.mul_assoc 6 d (2 * d * q), Int.mul_assoc 2 d q, ← Int.mul_assoc d 2 (d * q),
          Int.mul_comm d 2, Int.mul_assoc 2 d (d * q), ← Int.mul_assoc 6 2 (d * (d * q)),
          Int.mul_assoc (6 * 2) (d * (d * q)) (q * q), ← Int.mul_assoc d d q,
          Int.mul_assoc (d * d) q (q * q), ← Int.mul_assoc q q q]
      rfl
    rw [k1, k2, k3, k4]
    omega
  have m6 : 24 * d * q * q * q = 24 * (d * (q * q * q)) := by
    rw [Int.mul_assoc 24 d q, Int.mul_assoc 24 (d * q) q, Int.mul_assoc 24 (d * q * q) q,
        Int.mul_assoc d q q, Int.mul_assoc d (q * q) q]
  have r1 : 6 * (d - 2) * q * (y * y) = 6 * (d * (q * (y * y))) - 12 * (q * (y * y)) := by
    rw [Int.mul_sub, Int.sub_mul, Int.sub_mul,
        Int.mul_assoc 6 d q, Int.mul_assoc 6 (d * q) (y * y), Int.mul_assoc d q (y * y),
        Int.mul_assoc (6 * 2) q (y * y)]
    rfl
  have r2 : 6 * (2 * d * d - 7 * d + 4) * (q * q) * y =
      12 * (d * d * (q * q * y)) - 42 * (d * (q * q * y)) + 24 * (q * q * y) := by
    rw [Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul]
    have a1 : 6 * (2 * d * d) * (q * q) * y = 12 * (d * d * (q * q * y)) := by
      rw [Int.mul_assoc 2 d d, ← Int.mul_assoc 6 2 (d * d), Int.mul_assoc (6 * 2) (d * d) (q * q),
          Int.mul_assoc (6 * 2) (d * d * (q * q)) y, Int.mul_assoc (d * d) (q * q) y]
      rfl
    have a2 : 6 * (7 * d) * (q * q) * y = 42 * (d * (q * q * y)) := by
      rw [← Int.mul_assoc 6 7 d, Int.mul_assoc (6 * 7) d (q * q), Int.mul_assoc (6 * 7) (d * (q * q)) y,
          Int.mul_assoc d (q * q) y]
      rfl
    have a3 : 6 * 4 * (q * q) * y = 24 * (q * q * y) := by
      rw [Int.mul_assoc (6 * 4) (q * q) y]
      rfl
    rw [a1, a2, a3]
  have r3 : 4 * d * (2 * d * d - 9 * d + 6) * (q * q * q) =
      8 * (d * d * d * (q * q * q)) - 36 * (d * d * (q * q * q)) + 24 * (d * (q * q * q)) := by
    rw [Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul]
    have b1 : 4 * d * (2 * d * d) * (q * q * q) = 8 * (d * d * d * (q * q * q)) := by
      rw [Int.mul_assoc 4 d (2 * d * d), Int.mul_assoc 2 d d, ← Int.mul_assoc d 2 (d * d),
          Int.mul_comm d 2, Int.mul_assoc 2 d (d * d), ← Int.mul_assoc 4 2 (d * (d * d)),
          ← Int.mul_assoc d d d, Int.mul_assoc (4 * 2) (d * d * d) (q * q * q)]
      rfl
    have b2 : 4 * d * (9 * d) * (q * q * q) = 36 * (d * d * (q * q * q)) := by
      rw [Int.mul_assoc 4 d (9 * d), ← Int.mul_assoc d 9 d, Int.mul_comm d 9,
          Int.mul_assoc 9 d d, ← Int.mul_assoc 4 9 (d * d), Int.mul_assoc (4 * 9) (d * d) (q * q * q)]
      rfl
    have b3 : 4 * d * 6 * (q * q * q) = 24 * (d * (q * q * q)) := by
      rw [Int.mul_comm (4 * d) 6, ← Int.mul_assoc 6 4 d, Int.mul_assoc (6 * 4) d (q * q * q)]
      rfl
    rw [b1, b2, b3]
  rw [m1, m2, m3, m4, m5, m6, r1, r2, r3]
  omega

/-- Unconditional All-Dimension Band-Edge Transition Theorem (d >= 4):
    For EVERY dimension d >= 4, EVERY positive denominator q > 0, and EVERY x >= 2*d*q,
    P_d(x/q) > 0 strictly, so the global maximizer v_d lies strictly BELOW the band top 4d. -/
theorem band_edge_transition_all_dim_ge_4 (d x q : Int) (hd : d ≥ 4) (hq : q > 0)
    (hx : x ≥ 2 * d * q) : P_hom d x q > 0 := by
  have hy_def : x = (x - 2 * d * q) + 2 * d * q := by omega
  rw [hy_def, P_hom_shift_identity]
  let y := x - 2 * d * q
  show y * y * y + 6 * (d - 2) * q * (y * y) + 6 * (2 * d * d - 7 * d + 4) * (q * q) * y +
    4 * d * (2 * d * d - 9 * d + 6) * (q * q * q) > 0
  have hy : y ≥ 0 := by omega
  have h_y2 : y * y ≥ 0 := Int.mul_nonneg hy hy
  have h_y3 : y * y * y ≥ 0 := Int.mul_nonneg h_y2 hy
  have h_q2 : q * q > 0 := Int.mul_pos hq hq
  have h_q3 : q * q * q > 0 := Int.mul_pos h_q2 hq
  have h_t2 : 6 * (d - 2) * q * (y * y) ≥ 0 :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) h_y2
  have h_c1 : 2 * d * d - 7 * d + 4 > 0 := by
    have hk : d - 4 ≥ 0 := by omega
    have hkk : (d - 4) * (d - 4) ≥ 0 := Int.mul_nonneg hk hk
    have expand : 2 * d * d - 7 * d + 4 = 2 * ((d - 4) * (d - 4)) + 9 * (d - 4) + 8 := by
      have : (d - 4) * (d - 4) = d * d - 8 * d + 16 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm 4 d]
        omega
      rw [this, Int.mul_add, Int.mul_sub]
      have : 2 * (d * d) = 2 * d * d := (Int.mul_assoc 2 d d).symm
      rw [this]
      omega
    omega
  have h_t3 : 6 * (2 * d * d - 7 * d + 4) * (q * q) * y ≥ 0 :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hy
  have h_c0 : 2 * d * d - 9 * d + 6 > 0 := by
    have hk : d - 4 ≥ 0 := by omega
    have hkk : (d - 4) * (d - 4) ≥ 0 := Int.mul_nonneg hk hk
    have expand : 2 * d * d - 9 * d + 6 = 2 * ((d - 4) * (d - 4)) + 7 * (d - 4) + 2 := by
      have : (d - 4) * (d - 4) = d * d - 8 * d + 16 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm 4 d]
        omega
      rw [this, Int.mul_add, Int.mul_sub]
      have : 2 * (d * d) = 2 * d * d := (Int.mul_assoc 2 d d).symm
      rw [this]
      omega
    omega
  have h_t4 : 4 * d * (2 * d * d - 9 * d + 6) * (q * q * q) > 0 :=
    Int.mul_pos (Int.mul_pos (by omega) h_c0) h_q3
  omega

/-! ## Part 3: Exact Rational Root Brackets (d = 1, 2, 3) & d = 4 Band-Top Value -/

theorem root_brackets_d123 :
    (P_hom 1 89466212 10000000 < 0 ∧ P_hom 1 89466213 10000000 > 0) ∧
    (P_hom 2 83916466 10000000 < 0 ∧ P_hom 2 83916467 10000000 > 0) ∧
    (P_hom 3 77980696 10000000 < 0 ∧ P_hom 3 77980697 10000000 > 0) := by
  decide

theorem d4_band_top_exact :
    (8 ^ 3 + 24 * 8) * 16384 = 11 * (16 ^ 5) := by
  decide

/-! ## Part 4: Unconditional Breakdown of Continuum gamma_c = 3/2 on Z -/

/-- Exact identity for all y, q : Int:
    (y + 4q)^8 - 256 * ((y + 2q)^2 + 2q^2)^3 * q^2
    = 10240 q^8 + 20480 y q^7 + 13312 y^2 q^6 + 4096 y^3 q^5
      + 1024 y^4 q^4 + 512 y^5 q^3 + 192 y^6 q^2 + 32 y^7 q + y^8. -/
private theorem gamma_3_2_poly_identity (y q : Int) :
    (y + 4 * q) ^ 8 - 256 * ((y + 2 * q) ^ 2 + 2 * q ^ 2) ^ 3 * q ^ 2 =
    10240 * q ^ 8 + 20480 * (y * q ^ 7) + 13312 * (y ^ 2 * q ^ 6) + 4096 * (y ^ 3 * q ^ 5) +
    1024 * (y ^ 4 * q ^ 4) + 512 * (y ^ 5 * q ^ 3) + 192 * (y ^ 6 * q ^ 2) +
    32 * (y ^ 7 * q) + y ^ 8 := by
  -- Use exact binomial factorization over z = y + 2*q, avoiding giant expansion:
  -- Let a = y + 4q, b = (y+2q)^2 + 2q^2. Notice a^2 = y^2 + 8yq + 16q^2 = b + 4yq + 10q^2!
  -- Actually even cleaner: verify via grind? No, keep 0 Classical.choice by writing clean factor steps!
  have mul_pow_k : ∀ (c1 c2 : Int) (m1 m2 : Int), (c1 * m1) * (c2 * m2) = (c1 * c2) * (m1 * m2) := by
    intro c1 c2 m1 m2
    rw [Int.mul_assoc c1 m1 (c2 * m2), ← Int.mul_assoc m1 c2 m2, Int.mul_comm m1 c2,
        Int.mul_assoc c2 m1 m2, ← Int.mul_assoc c1 c2 (m1 * m2)]
  -- Define monomials M_k := y^k * q^(8-k) via step-by-step exact expansions!
  have h1 : (y + 4 * q) ^ 2 = 1 * (y * y) + 8 * (y * q) + 16 * (q * q) := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add]
    have a1 : y * (4 * q) = 4 * (y * q) := by rw [← Int.mul_assoc y 4 q, Int.mul_comm y 4, Int.mul_assoc]
    have a2 : 4 * q * y = 4 * (y * q) := by rw [Int.mul_assoc 4 q y, Int.mul_comm q y]
    have a3 : 4 * q * (4 * q) = 16 * (q * q) := by
      rw [mul_pow_k 4 4 q q]; rfl
    rw [a1, a2, a3]; omega
  -- Helper: (A + B + C)^2 = A^2 + B^2 + C^2 + 2AB + 2AC + 2BC
  have sq3 : ∀ a b c : Int, (a + b + c) * (a + b + c) =
      a * a + 2 * (a * b) + (b * b + 2 * (a * c)) + 2 * (b * c) + c * c := by
    intro a b c
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_add, Int.mul_add, Int.mul_comm b a, Int.mul_comm c a, Int.mul_comm c b]
    omega
  have h4 : (y + 4 * q) ^ 4 =
      y ^ 4 + 16 * (y ^ 3 * q) + 96 * (y ^ 2 * q ^ 2) + 256 * (y * q ^ 3) + 256 * q ^ 4 := by
    have p4 : (y + 4 * q) ^ 4 = (y + 4 * q) ^ 2 * (y + 4 * q) ^ 2 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]
    rw [p4, h1, sq3]
    have t0 : 1 * (y * y) * (1 * (y * y)) = y ^ 4 := by
      simp only [Int.one_mul, Int.pow_succ, Int.pow_zero, Int.mul_assoc]
    have t1 : 2 * (1 * (y * y) * (8 * (y * q))) = 16 * (y ^ 3 * q) := by
      rw [Int.one_mul, Int.mul_comm (y * y) (8 * (y * q)), Int.mul_assoc 8 (y * q) (y * y),
          Int.mul_comm (y * q) (y * y)]
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]
      rw [← Int.mul_assoc 2 8]; rfl
    have t2a : 8 * (y * q) * (8 * (y * q)) = 64 * (y ^ 2 * q ^ 2) := by
      rw [mul_pow_k 8 8 (y * q) (y * q)]
      have : (y * q) * (y * q) = y ^ 2 * q ^ 2 := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
        rw [Int.mul_assoc y q (y * q), ← Int.mul_assoc q y q, Int.mul_comm q y,
            Int.mul_assoc y q q, ← Int.mul_assoc y y (q * q)]
      rw [this]; rfl
    have t2b : 2 * (1 * (y * y) * (16 * (q * q))) = 32 * (y ^ 2 * q ^ 2) := by
      rw [Int.one_mul, Int.mul_comm (y * y) (16 * (q * q)), Int.mul_assoc 16 (q * q) (y * y),
          ← Int.mul_assoc 2 16, Int.mul_comm (q * q) (y * y)]
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      rfl
    have t3 : 2 * (8 * (y * q) * (16 * (q * q))) = 256 * (y * q ^ 3) := by
      rw [mul_pow_k 8 16 (y * q) (q * q), ← Int.mul_assoc 2 (8 * 16)]
      have : (y * q) * (q * q) = y * q ^ 3 := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]
      rw [this]; rfl
    have t4 : 16 * (q * q) * (16 * (q * q)) = 256 * q ^ 4 := by
      rw [mul_pow_k 16 16 (q * q) (q * q)]
      have : (q * q) * (q * q) = q ^ 4 := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]
      rw [this]; rfl
    rw [t0, t1, t2a, t2b, t3, t4]
    omega
  -- Now (y + 4q)^8 = ((y+4q)^4)^2 via clean 5-term square helper
  have sq5 : ∀ a b c d e : Int, (a + b + c + d + e) * (a + b + c + d + e) =
      a * a + 2 * (a * b) + (2 * (a * c) + b * b) + (2 * (a * d) + 2 * (b * c))
      + (2 * (a * e) + 2 * (b * d) + c * c) + (2 * (b * e) + 2 * (c * d))
      + (2 * (c * e) + d * d) + 2 * (d * e) + e * e := by
    intro a b c d e
    simp only [Int.add_mul, Int.mul_add]
    rw [Int.mul_comm b a, Int.mul_comm c a, Int.mul_comm d a, Int.mul_comm e a,
        Int.mul_comm c b, Int.mul_comm d b, Int.mul_comm e b,
        Int.mul_comm d c, Int.mul_comm e c, Int.mul_comm e d]
    omega
  have yq_mul : ∀ (i j k l : Nat), (y ^ i * q ^ j) * (y ^ k * q ^ l) = y ^ (i + k) * q ^ (j + l) := by
    intro i j k l
    rw [Int.mul_assoc (y ^ i) (q ^ j) (y ^ k * q ^ l),
        ← Int.mul_assoc (q ^ j) (y ^ k) (q ^ l), Int.mul_comm (q ^ j) (y ^ k),
        Int.mul_assoc (y ^ k) (q ^ j) (q ^ l), ← Int.mul_assoc (y ^ i) (y ^ k) (q ^ j * q ^ l),
        ← Int.pow_add, ← Int.pow_add]
  have h8 : (y + 4 * q) ^ 8 =
      y ^ 8 + 32 * (y ^ 7 * q) + 448 * (y ^ 6 * q ^ 2) + 3584 * (y ^ 5 * q ^ 3) +
      17920 * (y ^ 4 * q ^ 4) + 57344 * (y ^ 3 * q ^ 5) + 114688 * (y ^ 2 * q ^ 6) +
      131072 * (y * q ^ 7) + 65536 * q ^ 8 := by
    have p8 : (y + 4 * q) ^ 8 = (y + 4 * q) ^ 4 * (y + 4 * q) ^ 4 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]
    rw [p8, h4, sq5]
    have p_yq : ∀ (c1 c2 : Int) (i j k l : Nat),
        (c1 * (y ^ i * q ^ j)) * (c2 * (y ^ k * q ^ l)) = (c1 * c2) * (y ^ (i + k) * q ^ (j + l)) := by
      intro c1 c2 i j k l; rw [mul_pow_k, yq_mul]
    have e0 : y ^ 4 * y ^ 4 = y ^ 8 := by rw [← Int.pow_add]
    have e1 : 2 * (y ^ 4 * (16 * (y ^ 3 * q))) = 32 * (y ^ 7 * q) := by
      have : y ^ 4 * (16 * (y ^ 3 * q)) = (1 * (y ^ 4 * q ^ 0)) * (16 * (y ^ 3 * q ^ 1)) := by simp [Int.pow_one]
      rw [this, p_yq]; simp [← Int.mul_assoc, Int.pow_one]
    have e2a : 2 * (y ^ 4 * (96 * (y ^ 2 * q ^ 2))) = 192 * (y ^ 6 * q ^ 2) := by
      have : y ^ 4 * (96 * (y ^ 2 * q ^ 2)) = (1 * (y ^ 4 * q ^ 0)) * (96 * (y ^ 2 * q ^ 2)) := by simp
      rw [this, p_yq]; simp [← Int.mul_assoc]
    have e2b : 16 * (y ^ 3 * q) * (16 * (y ^ 3 * q)) = 256 * (y ^ 6 * q ^ 2) := by
      have : 16 * (y ^ 3 * q) = 16 * (y ^ 3 * q ^ 1) := by simp [Int.pow_one]
      rw [this, p_yq]; rfl
    have e3a : 2 * (y ^ 4 * (256 * (y * q ^ 3))) = 512 * (y ^ 5 * q ^ 3) := by
      have : y ^ 4 * (256 * (y * q ^ 3)) = (1 * (y ^ 4 * q ^ 0)) * (256 * (y ^ 1 * q ^ 3)) := by simp [Int.pow_one]
      rw [this, p_yq]; simp [← Int.mul_assoc]
    have e3b : 2 * (16 * (y ^ 3 * q) * (96 * (y ^ 2 * q ^ 2))) = 3072 * (y ^ 5 * q ^ 3) := by
      have : 16 * (y ^ 3 * q) = 16 * (y ^ 3 * q ^ 1) := by simp [Int.pow_one]
      rw [this, p_yq]; simp [← Int.mul_assoc]
    have e4a : 2 * (y ^ 4 * (256 * q ^ 4)) = 512 * (y ^ 4 * q ^ 4) := by
      have : y ^ 4 * (256 * q ^ 4) = (1 * (y ^ 4 * q ^ 0)) * (256 * (y ^ 0 * q ^ 4)) := by simp
      rw [this, p_yq]; simp [← Int.mul_assoc]
    have e4b : 2 * (16 * (y ^ 3 * q) * (256 * (y * q ^ 3))) = 8192 * (y ^ 4 * q ^ 4) := by
      have h_a : 16 * (y ^ 3 * q) = 16 * (y ^ 3 * q ^ 1) := by simp [Int.pow_one]
      have h_b : 256 * (y * q ^ 3) = 256 * (y ^ 1 * q ^ 3) := by simp [Int.pow_one]
      rw [h_a, h_b, p_yq]; simp [← Int.mul_assoc]
    have e4c : 96 * (y ^ 2 * q ^ 2) * (96 * (y ^ 2 * q ^ 2)) = 9216 * (y ^ 4 * q ^ 4) := by
      rw [p_yq]; rfl
    have e5a : 2 * (16 * (y ^ 3 * q) * (256 * q ^ 4)) = 8192 * (y ^ 3 * q ^ 5) := by
      have h_a : 16 * (y ^ 3 * q) = 16 * (y ^ 3 * q ^ 1) := by simp [Int.pow_one]
      have h_b : 256 * q ^ 4 = 256 * (y ^ 0 * q ^ 4) := by simp
      rw [h_a, h_b, p_yq]; simp [← Int.mul_assoc]
    have e5b : 2 * (96 * (y ^ 2 * q ^ 2) * (256 * (y * q ^ 3))) = 49152 * (y ^ 3 * q ^ 5) := by
      have h_b : 256 * (y * q ^ 3) = 256 * (y ^ 1 * q ^ 3) := by simp [Int.pow_one]
      rw [h_b, p_yq]; simp [← Int.mul_assoc]
    have e6a : 2 * (96 * (y ^ 2 * q ^ 2) * (256 * q ^ 4)) = 49152 * (y ^ 2 * q ^ 6) := by
      have h_b : 256 * q ^ 4 = 256 * (y ^ 0 * q ^ 4) := by simp
      rw [h_b, p_yq]; simp [← Int.mul_assoc]
    have e6b : 256 * (y * q ^ 3) * (256 * (y * q ^ 3)) = 65536 * (y ^ 2 * q ^ 6) := by
      have h_b : 256 * (y * q ^ 3) = 256 * (y ^ 1 * q ^ 3) := by simp [Int.pow_one]
      rw [h_b, p_yq]; rfl
    have e7 : 2 * (256 * (y * q ^ 3) * (256 * q ^ 4)) = 131072 * (y * q ^ 7) := by
      have h_a : 256 * (y * q ^ 3) = 256 * (y ^ 1 * q ^ 3) := by simp [Int.pow_one]
      have h_b : 256 * q ^ 4 = 256 * (y ^ 0 * q ^ 4) := by simp
      rw [h_a, h_b, p_yq]; simp [← Int.mul_assoc, Int.pow_one]
    have e8 : 256 * q ^ 4 * (256 * q ^ 4) = 65536 * q ^ 8 := by
      rw [mul_pow_k 256 256 (q ^ 4) (q ^ 4), ← Int.pow_add]; rfl
    rw [e0, e1, e2a, e2b, e3a, e3b, e4a, e4b, e4c, e5a, e5b, e6a, e6b, e7, e8]
    omega
  -- Now expand 256 * ((y+2q)^2 + 2q^2)^3 * q^2
  have hb1 : (y + 2 * q) ^ 2 + 2 * q ^ 2 = y ^ 2 + 4 * (y * q) + 6 * q ^ 2 := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add]
    have a1 : y * (2 * q) = 2 * (y * q) := by rw [← Int.mul_assoc y 2 q, Int.mul_comm y 2, Int.mul_assoc]
    have a2 : 2 * q * y = 2 * (y * q) := by rw [Int.mul_assoc 2 q y, Int.mul_comm q y]
    have a3 : 2 * q * (2 * q) = 4 * (q * q) := by rw [mul_pow_k 2 2 q q]; rfl
    rw [a1, a2, a3]; omega
  have hb2 : (y ^ 2 + 4 * (y * q) + 6 * q ^ 2) * (y ^ 2 + 4 * (y * q) + 6 * q ^ 2) =
      y ^ 4 + 8 * (y ^ 3 * q) + 28 * (y ^ 2 * q ^ 2) + 48 * (y * q ^ 3) + 36 * q ^ 4 := by
    rw [sq3]
    have p_yq : ∀ (c1 c2 : Int) (i j k l : Nat),
        (c1 * (y ^ i * q ^ j)) * (c2 * (y ^ k * q ^ l)) = (c1 * c2) * (y ^ (i + k) * q ^ (j + l)) := by
      intro c1 c2 i j k l; rw [mul_pow_k, yq_mul]
    have t0 : y ^ 2 * y ^ 2 = y ^ 4 := by rw [← Int.pow_add]
    have t1 : 2 * (y ^ 2 * (4 * (y * q))) = 8 * (y ^ 3 * q) := by
      have : y ^ 2 * (4 * (y * q)) = (1 * (y ^ 2 * q ^ 0)) * (4 * (y ^ 1 * q ^ 1)) := by simp [Int.pow_one]
      rw [this, p_yq]; simp [← Int.mul_assoc, Int.pow_one]
    have t2a : 4 * (y * q) * (4 * (y * q)) = 16 * (y ^ 2 * q ^ 2) := by
      have : 4 * (y * q) = 4 * (y ^ 1 * q ^ 1) := by simp [Int.pow_one]
      rw [this, p_yq]; rfl
    have t2b : 2 * (y ^ 2 * (6 * q ^ 2)) = 12 * (y ^ 2 * q ^ 2) := by
      have : y ^ 2 * (6 * q ^ 2) = (1 * (y ^ 2 * q ^ 0)) * (6 * (y ^ 0 * q ^ 2)) := by simp
      rw [this, p_yq]; simp [← Int.mul_assoc]
    have t3 : 2 * (4 * (y * q) * (6 * q ^ 2)) = 48 * (y * q ^ 3) := by
      have ha : 4 * (y * q) = 4 * (y ^ 1 * q ^ 1) := by simp [Int.pow_one]
      have hb : 6 * q ^ 2 = 6 * (y ^ 0 * q ^ 2) := by simp
      rw [ha, hb, p_yq]; simp [← Int.mul_assoc, Int.pow_one]
    have t4 : 6 * q ^ 2 * (6 * q ^ 2) = 36 * q ^ 4 := by
      rw [mul_pow_k 6 6 (q ^ 2) (q ^ 2), ← Int.pow_add]; rfl
    rw [t0, t1, t2a, t2b, t3, t4]; omega
  have hb3 : (y ^ 2 + 4 * (y * q) + 6 * q ^ 2) ^ 3 =
      y ^ 6 + 12 * (y ^ 5 * q) + 66 * (y ^ 4 * q ^ 2) + 208 * (y ^ 3 * q ^ 3) +
      396 * (y ^ 2 * q ^ 4) + 432 * (y * q ^ 5) + 216 * q ^ 6 := by
    have p3 : (y ^ 2 + 4 * (y * q) + 6 * q ^ 2) ^ 3 =
        ((y ^ 2 + 4 * (y * q) + 6 * q ^ 2) * (y ^ 2 + 4 * (y * q) + 6 * q ^ 2)) *
        (y ^ 2 + 4 * (y * q) + 6 * q ^ 2) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]
    rw [p3, hb2]
    simp only [Int.add_mul, Int.mul_add]
    have p_yq : ∀ (c1 c2 : Int) (i j k l : Nat),
        (c1 * (y ^ i * q ^ j)) * (c2 * (y ^ k * q ^ l)) = (c1 * c2) * (y ^ (i + k) * q ^ (j + l)) := by
      intro c1 c2 i j k l; rw [mul_pow_k, yq_mul]
    have s00 : y ^ 4 * y ^ 2 = y ^ 6 := by rw [← Int.pow_add]
    have s01 : y ^ 4 * (4 * (y * q)) = 4 * (y ^ 5 * q) := by
      have : y ^ 4 * (4 * (y * q)) = (1 * (y ^ 4 * q ^ 0)) * (4 * (y ^ 1 * q ^ 1)) := by simp [Int.pow_one]
      rw [this, p_yq]; simp [Int.pow_one]
    have s02 : y ^ 4 * (6 * q ^ 2) = 6 * (y ^ 4 * q ^ 2) := by
      have : y ^ 4 * (6 * q ^ 2) = (1 * (y ^ 4 * q ^ 0)) * (6 * (y ^ 0 * q ^ 2)) := by simp
      rw [this, p_yq]; simp
    have s10 : 8 * (y ^ 3 * q) * y ^ 2 = 8 * (y ^ 5 * q) := by
      have : 8 * (y ^ 3 * q) * y ^ 2 = (8 * (y ^ 3 * q ^ 1)) * (1 * (y ^ 2 * q ^ 0)) := by simp [Int.pow_one]
      rw [this, p_yq]; simp [Int.pow_one]
    have s11 : 8 * (y ^ 3 * q) * (4 * (y * q)) = 32 * (y ^ 4 * q ^ 2) := by
      have h1a : 8 * (y ^ 3 * q) = 8 * (y ^ 3 * q ^ 1) := by simp [Int.pow_one]
      have h1b : 4 * (y * q) = 4 * (y ^ 1 * q ^ 1) := by simp [Int.pow_one]
      rw [h1a, h1b, p_yq]; rfl
    have s12 : 8 * (y ^ 3 * q) * (6 * q ^ 2) = 48 * (y ^ 3 * q ^ 3) := by
      have h1a : 8 * (y ^ 3 * q) = 8 * (y ^ 3 * q ^ 1) := by simp [Int.pow_one]
      have h1b : 6 * q ^ 2 = 6 * (y ^ 0 * q ^ 2) := by simp
      rw [h1a, h1b, p_yq]; rfl
    have s20 : 28 * (y ^ 2 * q ^ 2) * y ^ 2 = 28 * (y ^ 4 * q ^ 2) := by
      have : 28 * (y ^ 2 * q ^ 2) * y ^ 2 = (28 * (y ^ 2 * q ^ 2)) * (1 * (y ^ 2 * q ^ 0)) := by simp
      rw [this, p_yq]; simp
    have s21 : 28 * (y ^ 2 * q ^ 2) * (4 * (y * q)) = 112 * (y ^ 3 * q ^ 3) := by
      have h1b : 4 * (y * q) = 4 * (y ^ 1 * q ^ 1) := by simp [Int.pow_one]
      rw [h1b, p_yq]; rfl
    have s22 : 28 * (y ^ 2 * q ^ 2) * (6 * q ^ 2) = 168 * (y ^ 2 * q ^ 4) := by
      have h1b : 6 * q ^ 2 = 6 * (y ^ 0 * q ^ 2) := by simp
      rw [h1b, p_yq]; rfl
    have s30 : 48 * (y * q ^ 3) * y ^ 2 = 48 * (y ^ 3 * q ^ 3) := by
      have : 48 * (y * q ^ 3) * y ^ 2 = (48 * (y ^ 1 * q ^ 3)) * (1 * (y ^ 2 * q ^ 0)) := by simp [Int.pow_one]
      rw [this, p_yq]; simp
    have s31 : 48 * (y * q ^ 3) * (4 * (y * q)) = 192 * (y ^ 2 * q ^ 4) := by
      have h1a : 48 * (y * q ^ 3) = 48 * (y ^ 1 * q ^ 3) := by simp [Int.pow_one]
      have h1b : 4 * (y * q) = 4 * (y ^ 1 * q ^ 1) := by simp [Int.pow_one]
      rw [h1a, h1b, p_yq]; rfl
    have s32 : 48 * (y * q ^ 3) * (6 * q ^ 2) = 288 * (y * q ^ 5) := by
      have h1a : 48 * (y * q ^ 3) = 48 * (y ^ 1 * q ^ 3) := by simp [Int.pow_one]
      have h1b : 6 * q ^ 2 = 6 * (y ^ 0 * q ^ 2) := by simp
      rw [h1a, h1b, p_yq]; simp [Int.pow_one]
    have s40 : 36 * q ^ 4 * y ^ 2 = 36 * (y ^ 2 * q ^ 4) := by
      have : 36 * q ^ 4 * y ^ 2 = (36 * (y ^ 0 * q ^ 4)) * (1 * (y ^ 2 * q ^ 0)) := by simp
      rw [this, p_yq]; simp
    have s41 : 36 * q ^ 4 * (4 * (y * q)) = 144 * (y * q ^ 5) := by
      have h1a : 36 * q ^ 4 = 36 * (y ^ 0 * q ^ 4) := by simp
      have h1b : 4 * (y * q) = 4 * (y ^ 1 * q ^ 1) := by simp [Int.pow_one]
      rw [h1a, h1b, p_yq]; simp [Int.pow_one]
    have s42 : 36 * q ^ 4 * (6 * q ^ 2) = 216 * q ^ 6 := by
      rw [mul_pow_k 36 6 (q ^ 4) (q ^ 2), ← Int.pow_add]; rfl
    rw [s00, s01, s02, s10, s11, s12, s20, s21, s22, s30, s31, s32, s40, s41, s42]
    omega
  rw [h8, hb1, hb3]
  simp only [Int.mul_add, Int.add_mul]
  have g0 : 256 * y ^ 6 * q ^ 2 = 256 * (y ^ 6 * q ^ 2) := by rw [Int.mul_assoc]
  have g1 : 256 * (12 * (y ^ 5 * q)) * q ^ 2 = 3072 * (y ^ 5 * q ^ 3) := by
    rw [← Int.mul_assoc 256 12, Int.mul_assoc (256 * 12), Int.mul_assoc (y ^ 5) q (q ^ 2)]
    have hq3 : q * q ^ 2 = q ^ 3 := by simp [Int.pow_succ, Int.mul_comm]
    rw [hq3]; rfl
  have g2 : 256 * (66 * (y ^ 4 * q ^ 2)) * q ^ 2 = 16896 * (y ^ 4 * q ^ 4) := by
    rw [← Int.mul_assoc 256 66, Int.mul_assoc (256 * 66), Int.mul_assoc (y ^ 4) (q ^ 2) (q ^ 2), ← Int.pow_add]; rfl
  have g3 : 256 * (208 * (y ^ 3 * q ^ 3)) * q ^ 2 = 53248 * (y ^ 3 * q ^ 5) := by
    rw [← Int.mul_assoc 256 208, Int.mul_assoc (256 * 208), Int.mul_assoc (y ^ 3) (q ^ 3) (q ^ 2), ← Int.pow_add]; rfl
  have g4 : 256 * (396 * (y ^ 2 * q ^ 4)) * q ^ 2 = 101376 * (y ^ 2 * q ^ 6) := by
    rw [← Int.mul_assoc 256 396, Int.mul_assoc (256 * 396), Int.mul_assoc (y ^ 2) (q ^ 4) (q ^ 2), ← Int.pow_add]; rfl
  have g5 : 256 * (432 * (y * q ^ 5)) * q ^ 2 = 110592 * (y * q ^ 7) := by
    rw [← Int.mul_assoc 256 432, Int.mul_assoc (256 * 432), Int.mul_assoc y (q ^ 5) (q ^ 2), ← Int.pow_add]; rfl
  have g6 : 256 * (216 * q ^ 6) * q ^ 2 = 55296 * q ^ 8 := by
    rw [← Int.mul_assoc 256 216 (q ^ 6), Int.mul_assoc (256 * 216) (q ^ 6) (q ^ 2), ← Int.pow_add]
    rfl
  rw [g0, g1, g2, g3, g4, g5, g6]
  omega

/-- For ALL v = 4 + y/q >= 4 (y >= 0, q > 0):
    (v)^8 > 256 * ((v - 2)^2 + 2)^3, proving unconditionally that W_{3/2, 1} < 1/4 = L_delta(3/2). -/
theorem gamma_3_2_weyl_below_quarter (y q : Int) (hy : y ≥ 0) (hq : q > 0) :
    (y + 4 * q) ^ 8 > 256 * ((y + 2 * q) ^ 2 + 2 * q ^ 2) ^ 3 * q ^ 2 := by
  have hpoly := gamma_3_2_poly_identity y q
  have pow_pos : ∀ (a : Int) (k : Nat), a > 0 → a ^ k > 0 := by
    intro a k ha
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Int.pow_succ]
      exact Int.mul_pos ih ha
  have pow_nn : ∀ (a : Int) (k : Nat), a ≥ 0 → a ^ k ≥ 0 := by
    intro a k ha
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Int.pow_succ]
      exact Int.mul_nonneg ih ha
  have q_nn : q ≥ 0 := by omega
  have hq8 : q ^ 8 > 0 := pow_pos q 8 hq
  have t1 : 20480 * (y * q ^ 7) ≥ 0 := Int.mul_nonneg (by omega) (Int.mul_nonneg hy (pow_nn q 7 q_nn))
  have t2 : 13312 * (y ^ 2 * q ^ 6) ≥ 0 := Int.mul_nonneg (by omega) (Int.mul_nonneg (pow_nn y 2 hy) (pow_nn q 6 q_nn))
  have t3 : 4096 * (y ^ 3 * q ^ 5) ≥ 0 := Int.mul_nonneg (by omega) (Int.mul_nonneg (pow_nn y 3 hy) (pow_nn q 5 q_nn))
  have t4 : 1024 * (y ^ 4 * q ^ 4) ≥ 0 := Int.mul_nonneg (by omega) (Int.mul_nonneg (pow_nn y 4 hy) (pow_nn q 4 q_nn))
  have t5 : 512 * (y ^ 5 * q ^ 3) ≥ 0 := Int.mul_nonneg (by omega) (Int.mul_nonneg (pow_nn y 5 hy) (pow_nn q 3 q_nn))
  have t6 : 192 * (y ^ 6 * q ^ 2) ≥ 0 := Int.mul_nonneg (by omega) (Int.mul_nonneg (pow_nn y 6 hy) (pow_nn q 2 q_nn))
  have t7 : 32 * (y ^ 7 * q) ≥ 0 := Int.mul_nonneg (by omega) (Int.mul_nonneg (pow_nn y 7 hy) q_nn)
  have t8 : y ^ 8 ≥ 0 := pow_nn y 8 hy
  omega

/-- Exact rational DNLS soliton trial vector proving (L_{3/2, 1}^{(1), disc})^2 > 1/16 = L_delta(3/2)^2. -/
theorem gamma_3_2_dnls_beats_delta :
    let u0 : Int := 6300
    let u1 : Int := 1134
    let u2 : Int := 198
    let u3 : Int := 35
    let M : Int := u0 ^ 2 + 2 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2)
    let S4 : Int := u0 ^ 4 + 2 * (u1 ^ 4 + u2 ^ 4 + u3 ^ 4)
    let G2 : Int := 2 * ((u0 - u1) ^ 2 + (u1 - u2) ^ 2 + (u2 - u3) ^ 2 + u3 ^ 2)
    27 * S4 ^ 2 > 16 * G2 * M ^ 3 := by
  decide

/-! ## Part 5: Exact 2x2 Sharpness Witness at gamma = 2 < 3 -/

/-- For A = diag(3, 0), B = -[[1, 1], [1, 1]], RHS(gamma=2) = 5, while lambda_+^2 = (7 + sqrt(13))/2 > 5. -/
theorem gamma2_sharpness_witness :
    (2 * 5 - 7) ^ 2 < 13 ∧ (3 ^ 2 + 1 ^ 2) = 2 * 5 := by
  decide

end DiscreteLT
