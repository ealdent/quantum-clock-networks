import TorusShearVacBranch

/-! # Geometric checks on the homogeneous axis -/
noncomputable section
namespace ADM.Quantum.TorusShearVac
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open TorusQuantum (Width Mode Occ)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {S : Finset Site} {c s r x y : ℝ}

variable (u : TorusModuli.Chart S s c) (h : Inside s u.t (line S r x y))

/-- The exact volume term is removed in this canonical chart. On a
scale slice the remaining one-form is 2 y dx. -/
theorem canonical_line (r x y dr dx dy : ℝ) :
    u.liouville (line S r x y) (line S dr dx dy) =
      c * LatticeReduced.dVol (u.z (line S r x y))
        (u.tangent (line S r x y) (line S dr dx dy)) +
      2*dx*y + dr*u.scaleMomentum (line S r x y) := by
  rw [u.pullback]
  simp only [line,line_pair]

include h in
theorem recover_line :
    TorusModuli.decode S c (u.z (line S r x y)) (u.W (line S r x y)).P = line S r x y :=
  u.decode_data h

include h in
theorem volume_line :
    avg (g (u.z (line S r x y))).v = Real.exp (3*r) * Real.sqrt (1-x^2) := by
  have e : (g (u.core (line S r x y))).v = constR R (Real.sqrt (1-x^2)) := by
    apply eval_ext
    intro a
    have hv := congrArg (eval a) (g_square (u.core (line S r x y)))
    have he : eval a (det (blocks 1 x)) = 1-x^2 := by
      rw [← det_blocks x]
      simp only [det,map_mul,map_add,map_sub,blocks_eval]
    rw [map_mul,← sq,line_metric u h,he] at hv
    rw [show eval a (constR R (Real.sqrt (1-x^2))) = Real.sqrt (1-x^2) from
      (eval a).commutes _,← hv,Real.sqrt_sq (g_positive _ _).le]
  rw [TorusModuli.Chart.z,EinsteinKinetic.scaled_v,e]
  change avg (constR R (Real.exp (3*r)) * constR R (Real.sqrt (1-x^2))) = _
  have he (a : ℝ) : constR R a = a • (1:R) := by rw [Algebra.smul_def,mul_one]; rfl
  rw [he,he,smul_mul_assoc,one_mul,map_smul,map_smul,avg_one]
  simp

include h in
theorem volume_loss (hx : x ≠ 0) :
    avg (g (u.z (line S r x y))).v < Real.exp (3*r) := by
  rw [volume_line u h]
  exact mul_lt_of_lt_one_right (Real.exp_pos _) (Real.sqrt_lt' one_pos |>.mpr
    (by rw [one_pow]; exact sub_lt_self _ (sq_pos_of_ne_zero hx)))

include h in
theorem line_injective {d : ℝ} {v : TorusModuli.Chart S d c} {a b t : ℝ}
    (hv : Inside d v.t (line S t a b))
    (he : (u.z (line S r x y),(u.W (line S r x y)).P) =
      (v.z (line S t a b),(v.W (line S t a b)).P)) :
    r = t ∧ x = a ∧ y = b := by
  have hd : line S r x y = line S t a b :=
    (recover_line u h).symm.trans
      ((congrArg (fun p : Q × Tensor R => TorusModuli.decode S c p.1 p.2) he).trans
        (recover_line v hv))
  have hn : Real.sqrt 2 ≠ 0 := by positivity
  refine ⟨congrArg Prod.fst hd,mul_left_cancel₀ hn ?_,mul_left_cancel₀ hn ?_⟩
  · simpa [line,shear] using congrArg (fun p : Input S => p.2.1.1 0) hd
  · simpa [line,shear] using congrArg (fun p : Input S => p.2.2.1 0) hd

#print axioms canonical_line
#print axioms volume_line
#print axioms volume_loss
#print axioms line_injective

end ADM.Quantum.TorusShearVac
