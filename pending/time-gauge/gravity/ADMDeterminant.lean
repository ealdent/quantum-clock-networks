import ADMHamiltonian

/-!
# Constructing the geometric data from an arbitrary metric

Use the full 3 by 3 determinant, including all off-diagonal entries.
There is no ansatz on their position dependence. We first work over
the differential algebra, then construct the positive square root
and reciprocal on the smooth torus in ADMGeometry.
-/
noncomputable section
namespace ADM
open Finset
variable {R : Type} [CommRing R]

def det (q : Tensor R) : R :=
  q 0 0 * (q 1 1 * q 2 2 - q 1 2 * q 2 1) -
  q 0 1 * (q 1 0 * q 2 2 - q 1 2 * q 2 0) +
  q 0 2 * (q 1 0 * q 2 1 - q 1 1 * q 2 0)

def cof (q : Tensor R) : Tensor R :=
  ![![q 1 1 * q 2 2 - q 1 2 * q 2 1, q 1 2 * q 2 0 - q 1 0 * q 2 2, q 1 0 * q 2 1 - q 1 1 * q 2 0],
    ![q 0 2 * q 2 1 - q 0 1 * q 2 2, q 0 0 * q 2 2 - q 0 2 * q 2 0, q 0 1 * q 2 0 - q 0 0 * q 2 1],
    ![q 0 1 * q 1 2 - q 0 2 * q 1 1, q 0 2 * q 1 0 - q 0 0 * q 1 2, q 0 0 * q 1 1 - q 0 1 * q 1 0]]

theorem adjugate (q : Tensor R) : act (transpose (cof q)) q = det q • delta := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [act, transpose, cof, det, delta, Fin.sum_univ_three] <;> ring

theorem cofactor_sym {q : Tensor R} (h : Sym q) : Sym (cof q) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [cof, h 1 0, h 2 0, h 2 1] <;> ring

def detJet (q : Tensor (Jet R)) : Jet R :=
  q 0 0 ⋆ (q 1 1 ⋆ q 2 2 - q 1 2 ⋆ q 2 1) -
  q 0 1 ⋆ (q 1 0 ⋆ q 2 2 - q 1 2 ⋆ q 2 0) +
  q 0 2 ⋆ (q 1 0 ⋆ q 2 1 - q 1 1 ⋆ q 2 0)

theorem det_expansion (q h : Tensor R) :
    detJet (jetT q h) = (det q, pair (cof q) h) := by
  apply Prod.ext
  · rfl
  · simp [detJet, jetT, jetMul, pair, cof, Fin.sum_univ_three]
    ring

def invMetric (q : Tensor R) (w : R) : Tensor R := (w*w) • cof q

theorem inv_metric {q : Tensor R} {v w : R} (hs : Sym q) (hv : v*v = det q) (hw : v*w = 1) :
    act (invMetric q w) q = delta := by
  have h := adjugate q
  rw [sym_transpose (cofactor_sym hs)] at h
  unfold invMetric
  rw [scale_act, h, ← hv, ← mul_smul]
  have e : w*w*(v*v) = 1 := by
    calc
      _ = (v*w)*(v*w) := by ring
      _ = 1 := by rw [hw, one_mul]
  rw [e, one_smul]

theorem cof_eq {q : Tensor R} {v w : R} (hw : v*w = 1) :
    cof q = (v*v) • invMetric q w := by
  unfold invMetric
  rw [← mul_smul]
  have e : v*v*(w*w) = 1 := by
    calc
      _ = (v*w)*(v*w) := by ring
      _ = 1 := by rw [hw, one_mul]
  rw [e, one_smul]

variable [Algebra ℝ R] {C : Chart R}

theorem det_spatial (q : Tensor R) (k : I) :
    C.d k (det q) = pair (cof q) (dT C k q) := by
  simp [det, Derivation.leibniz, pair, cof, dT, Fin.sum_univ_three]
  ring

/-- Christoffel symbols of the first kind, in index order ℓ,i,j. -/
def firstKind (C : Chart R) (q : Tensor R) : Connection R := fun l i j =>
  half R * (C.d i (q l j) + C.d j (q l i) - C.d l (q i j))

def levi (C : Chart R) (q b : Tensor R) : Connection R := fun a i j =>
  ∑ l, b a l * firstKind C q l i j

theorem levi_sym {q : Tensor R} (b : Tensor R) (hs : Sym q) (a i j : I) :
    levi C q b a i j = levi C q b a j i := by
  unfold levi firstKind
  apply sum_congr rfl
  intro l _
  rw [hs i j, add_comm (C.d i _)]

theorem levi_compatible {q b : Tensor R} (hs : Sym q) (hb : Sym b) (hi : act b q = delta)
    (k i j : I) :
    C.d k (q i j) =
      ∑ l, (levi C q b l k i * q l j + levi C q b l k j * q i l) := by
  have hj : act q b = delta := by
    have t := congrArg transpose hi
    rw [transpose_act, sym_transpose hs, sym_transpose hb, sym_transpose delta_sym] at t
    exact t
  have y (x z : I) : (∑ l, q z l * levi C q b l k x) = firstKind C q z k x :=
    sum_hit q b hj (fun l => firstKind C q l k x) z
  rw [sum_add_distrib]
  have u : (∑ l, levi C q b l k i * q l j) = firstKind C q j k i := by
    rw [← y]
    exact sum_congr rfl fun l _ => by rw [hs l j, mul_comm]
  have u' : (∑ l, levi C q b l k j * q i l) = firstKind C q i k j := by
    rw [← y]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [u, u']
  unfold firstKind
  rw [hs j i, hs j k, hs i k]
  linear_combination -(C.d k (q i j)) * (two_half (R := R))

/-- The parallel-volume identity is a theorem when v²=det q. -/
theorem parallel_of_det {q : Tensor R} {v w : R}
    (hs : Sym q) (hv : v*v = det q) (hw : v*w = 1) (k : I) :
    C.d k v = v * trace (levi C q (invMetric q w)) k := by
  let b := invMetric q w
  let G := levi C q b
  have hi : act b q = delta := inv_metric hs hv hw
  have hb : Sym b := fun i j => congrArg (w*w * ·) (cofactor_sym hs i j)
  have hg : dT C k q = act (transpose (slice G k)) q + act q (slice G k) := by
    ext i j
    simp only [dT, levi_compatible hs hb hi, act, transpose, Pi.add_apply, sum_add_distrib]
    exact congrArg (_ + ·) (sum_congr rfl fun _ _ => mul_comm _ _)
  have h : pair b (dT C k q) = 2 * trace G k := by
    rw [hg, pair_add, pair_act_right, sym_transpose hs, hi, pair_transpose, sym_transpose delta_sym,
      pair_delta, pair_act, sym_transpose hs]
    have t := congrArg transpose hi
    rw [transpose_act, sym_transpose hb, sym_transpose hs, sym_transpose delta_sym] at t
    rw [t, pair_delta, two_mul]
    rfl
  have e := congrArg (C.d k) hv
  rw [Derivation.leibniz, smul_eq_mul, det_spatial, cof_eq hw,
    pair_comm (_ • _), pair_mul, pair_comm, h] at e
  change C.d k v = v * trace G k
  linear_combination (half R * w) * e -
    (C.d k v - v * trace G k) * ((v*w) * (two_half (R := R)) + hw)

def fromMetric (C : Chart R) (q : Tensor R) (v w : R)
    (hs : Sym q) (hv : v*v = det q) (hw : v*w = 1) : Metric C where
  q := q
  b := invMetric q w
  v := v
  w := w
  G := levi C q (invMetric q w)
  sq := hs
  sb := fun i j => congrArg (w*w * ·) (cofactor_sym hs i j)
  inverse := inv_metric hs hv hw
  volume := hw
  torsion := levi_sym _ hs
  metric := levi_compatible hs (fun i j => congrArg (w*w * ·) (cofactor_sym hs i j))
    (inv_metric hs hv hw)
  parallel := parallel_of_det hs hv hw

/-- The volume change used in the Hamiltonian preserves the defining
determinant equation to first order for every metric perturbation. -/
theorem volume_derivative {q : Tensor R} {v w : R}
    (hs : Sym q) (hv : v*v = det q) (hw : v*w = 1) (T : Tensor R) :
    let g := fromMetric C q v w hs hv hw
    (v, g.dv T) ⋆ (v, g.dv T) = detJet (jetT q (both q T)) := by
  let g := fromMetric C q v w hs hv hw
  have h : pair (cof q) (both q T) = v*v * pair q T := by
    rw [cof_eq hw, pair_comm, pair_mul, pair_comm, pair_both _ _ _ hs,
      show both q (invMetric q w) = q from g.lower_inverse, pair_comm]
  rw [det_expansion, h]
  apply Prod.ext
  · exact hv
  · change half R * v * pair q T * v + v * (half R * v * pair q T) = _
    linear_combination v*v*pair q T * (two_half (R := R))

#print axioms adjugate
#print axioms det_expansion
#print axioms levi_compatible
#print axioms parallel_of_det
#print axioms volume_derivative
end ADM
