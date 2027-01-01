import ADMBracket

/-!
# Lie derivatives of tensors and densities

The shift acts by an ordinary directional derivative plus a matrix
acting on each index and a divergence term for each density weight.
These rules are derived in coordinates and used for the mixed and
two-shift brackets.
-/
noncomputable section
namespace ADM
open Finset
variable {R : Type} [CommRing R]

theorem transpose_sub (A B : Tensor R) :
    transpose (A - B) = transpose A - transpose B := rfl

theorem transpose_scale (A : Tensor R) (r : R) : transpose (r • A) = r • transpose A := rfl

theorem act_sub (A B D : Tensor R) : act A (B - D) = act A B - act A D := by
  ext i j
  simp only [act, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem sub_act (A B D : Tensor R) : act (A - B) D = act A D - act B D := by
  ext i j
  simp only [act, Pi.sub_apply, sub_mul, sum_sub_distrib]

theorem act_neg (A B : Tensor R) : act A (-B) = -act A B := by
  ext i j
  simp [act]

theorem neg_act (A B : Tensor R) : act (-A) B = -act A B := by
  ext i j
  simp [act]

theorem act_sum (A : Tensor R) (B : I → Tensor R) :
    act A (∑ k, B k) = ∑ k, act A (B k) := by
  ext i j
  simp only [act, Finset.sum_apply, mul_sum]
  rw [sum_comm]

theorem sum_act (A : I → Tensor R) (B : Tensor R) :
    act (∑ k, A k) B = ∑ k, act (A k) B := by
  ext i j
  simp only [act, Finset.sum_apply, sum_mul]
  rw [sum_comm]

theorem transpose_sum (A : I → Tensor R) :
    transpose (∑ k, A k) = ∑ k, transpose (A k) := by
  ext i j
  simp only [transpose, Finset.sum_apply]

theorem add_pair (A B D : Tensor R) : pair (A+B) D = pair A D + pair B D := by
  rw [pair_comm, pair_add, pair_comm D, pair_comm D]

theorem sub_pair (A B D : Tensor R) : pair (A-B) D = pair A D - pair B D := by
  rw [pair_comm, pair_sub, pair_comm D, pair_comm D]

theorem scale_pair (A B : Tensor R) (f : R) : pair (f • A) B = f * pair A B := by
  rw [pair_comm, pair_mul, pair_comm]

variable [Algebra ℝ R] {C : Chart R}

def flow (C : Chart R) (U : Vec R) (A : Tensor R) : Tensor R := fun i j => C.dir U (A i j)

/-- Coordinate drag of a contravariant tensor of weight zero. -/
def up (C : Chart R) (U : Vec R) (A : Tensor R) : Tensor R :=
  flow C U A - (act (transpose (jac C U)) A + act A (jac C U))

def densityRate (C : Chart R) (U : Vec R) (a : R) := C.dir U a + C.div U * a

def momentumRate (C : Chart R) (U : Vec R) (P : Tensor R) :=
  up C U P + C.div U • P

variable (C) (U V : Vec R) (A B : Tensor R)

theorem lie_eq :
    lie C U A = flow C U A + act (jac C U) A + act A (transpose (jac C U)) := by
  ext i j
  simp only [lie, flow, Electric.Chart.dir, act, transpose, jac, Pi.add_apply, sum_add_distrib]
  congr 2
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem lie_sym (h : Sym A) : Sym (lie C U A) := by
  intro i j
  simp only [lie]
  exact sum_congr rfl fun k _ => by rw [h i j, h k j, h i k]; ring

theorem up_sym (h : Sym A) : Sym (up C U A) := by
  have e : transpose (flow C U A) = flow C U A :=
    funext fun i => funext fun j => congrArg _ (h j i)
  have s : transpose (up C U A) = up C U A := by
    simp only [up, transpose_sub, transpose_add, transpose_act, transpose_transpose, e, sym_transpose h]
    rw [add_comm (act A _)]
  exact fun i j => congrFun (congrFun s j) i

theorem dir_sum (r : I → R) : C.dir U (∑ i, r i) = ∑ i, C.dir U (r i) := by
  simp only [Electric.Chart.dir, map_sum, mul_sum]
  rw [sum_comm]

theorem d_dir (i : I) (r : R) :
    C.d i (C.dir U r) = C.dir U (C.d i r) + ∑ a, jac C U i a * C.d a r := by
  simp only [Electric.Chart.dir, map_sum, Derivation.leibniz, smul_eq_mul, jac, sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun a _ => by rw [C.commute i a]
  · exact sum_congr rfl fun _ _ => mul_comm _ _

theorem dT_flow (i : I) :
    dT C i (flow C U A) =
    flow C U (dT C i A) + ∑ a, jac C U i a • dT C a A := by
  ext j k
  simp only [dT, flow, d_dir, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem dT_add (i : I) :
    dT C i (A+B) = dT C i A + dT C i B := by
  ext j k
  simp only [dT, Pi.add_apply, map_add]

theorem dT_sub (i : I) :
    dT C i (A-B) = dT C i A - dT C i B := by
  ext j k
  simp only [dT, Pi.sub_apply, map_sub]

theorem dT_sum (i : I) (F : I → Tensor R) : dT C i (∑ a, F a) = ∑ a, dT C i (F a) := by
  ext j k
  simp only [dT, Finset.sum_apply, map_sum]

theorem dT_commute (i j : I) : dT C i (dT C j A) = dT C j (dT C i A) :=
  funext fun _ => funext fun _ => C.commute i j _

theorem dT_transpose (i : I) : dT C i (transpose A) = transpose (dT C i A) := rfl

theorem flow_act : flow C U (act A B) = act (flow C U A) B + act A (flow C U B) := by
  ext i j
  simp only [flow, act, dir_sum, Electric.Chart.dir_mul, sum_add_distrib, Pi.add_apply]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem flow_add : flow C U (A+B) = flow C U A + flow C U B := by
  ext i j
  simp only [flow, Pi.add_apply, Electric.Chart.dir_add]

theorem flow_sub : flow C U (A-B) = flow C U A - flow C U B := by
  ext i j
  simp only [flow, Pi.sub_apply, Electric.Chart.dir_sub]

theorem flow_transpose : flow C U (transpose A) = transpose (flow C U A) := rfl

theorem flow_pair :
    C.dir U (pair A B) = pair (flow C U A) B + pair A (flow C U B) := by
  simp only [pair, flow, dir_sum, Electric.Chart.dir_mul, sum_add_distrib]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem up_lie :
    pair (up C U A) B + pair A (lie C U B) = C.dir U (pair A B) := by
  rw [up, lie_eq, sub_pair, add_pair, pair_add, pair_add, pair_act A (jac C U),
    pair_act_right A B, transpose_transpose, flow_pair]
  abel

theorem momentum_lie :
    pair (momentumRate C U A) B + pair A (lie C U B) = densityRate C U (pair A B) := by
  rw [momentumRate, add_pair, scale_pair, densityRate, ← up_lie]
  abel

theorem each_density (L : Integral C) (a : R) : L.avg (densityRate C U a) = 0 := by
  have e := total_derivative L (a • U)
  rw [Electric.Chart.div_mul, mul_comm, add_comm] at e
  exact e

theorem smear_density (L : Integral C) (a b : R) :
    L.avg (b * densityRate C U a) = -L.avg (C.dir U b * a) := by
  have e := each_density C U L (b*a)
  have h : densityRate C U (b*a) = b * densityRate C U a + C.dir U b * a := by
    rw [densityRate, densityRate, C.dir_mul]
    ring
  rw [h, map_add] at e
  exact eq_neg_of_add_eq_zero_left e

theorem jac_br :
    jac C (C.br U V) =
      flow C U (jac C V) - flow C V (jac C U) +
      act (jac C U) (jac C V) - act (jac C V) (jac C U) := by
  ext i j
  simp only [jac, Electric.Chart.br, flow, act, map_sub, d_dir, Pi.sub_apply, Pi.add_apply]
  abel

theorem flow_br :
    flow C (C.br U V) A = flow C U (flow C V A) - flow C V (flow C U A) :=
  funext fun _ => funext fun _ => C.br_dir U V _

theorem lie_br :
    lie C U (lie C V A) - lie C V (lie C U A) = lie C (C.br U V) A := by
  simp only [lie_eq, flow_add, flow_act, flow_transpose, flow_br, jac_br, transpose_sub,
    transpose_add, transpose_act, act_add, add_act, act_sub, sub_act, act_assoc]
  abel

#print axioms up_lie
#print axioms smear_density
#print axioms lie_br
end ADM
