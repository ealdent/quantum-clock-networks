import EinsteinLoopJet

/-! # Weighted pairing and commutators with conformal time -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Loop
open Filter Set Flow RadialTT Flow.DeSitter Flow.DeSitter.Torus
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Window
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096


variable {s t c : ℝ} {u v w : ℝ → ℂ}

theorem path_star (c r : ℝ) : conj (path c r) = -path c r := by
  simp only [path,point,map_div₀,map_mul,Complex.conj_I,Complex.conj_ofReal,neg_div]

theorem contact_path (s t c : ℝ) (u v : ℝ → ℂ) :
    contact s t c (fun r => path c r * u r) v =
    -contact s t c u (fun r => path c r * v r) := by
  rw [contact,contact,← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun r _ => ?_
  rw [raise,raise,map_mul,path_star]
  ring

theorem contact_add (hu : Bump s t u) (hv : Bump s t v) (hw : Bump s t w) (c : ℝ) :
    contact s t c u (fun r => v r + w r) =
    contact s t c u v + contact s t c u w := by
  have h : Continuous (fun r => conj (u r)) := continuous_star.comp hu.regular.continuous
  rw [contact,contact,contact,← intervalIntegral.integral_add
    ((h.mul (hv.raise c).regular.continuous).intervalIntegrable _ _)
    ((h.mul (hw.raise c).regular.continuous).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only [raise,add_mul,mul_add]

theorem contact_scale (s t c : ℝ) (u v : ℝ → ℂ) (a : ℂ) :
    contact s t c u (fun r => a * v r) = a * contact s t c u v := by
  rw [contact,contact,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only [raise]; ring

theorem contact_add' (hu : Bump s t u) (hv : Bump s t v) (hw : Bump s t w) (c : ℝ) :
    contact s t c (fun r => u r + v r) w =
    contact s t c u w + contact s t c v w := by
  rw [← contact_star _ _ _ _ (fun r => u r + v r),contact_add hw hu hv,
    map_add,contact_star,contact_star]

theorem contact_scale' (s t c : ℝ) (u v : ℝ → ℂ) (a : ℂ) :
    contact s t c (fun r => a * u r) v = conj a * contact s t c u v := by
  rw [← contact_star _ _ _ _ (fun r => a * u r),contact_scale,map_mul,contact_star]

theorem jet_move (hu : Bump s t u) (c : ℝ) (j k : ℕ) :
    contact s t c (jet c u j) (jet c u (k+1)) =
      -contact s t c (jet c u (j+1)) (jet c u k) := by
  rw [show jet c u (j+1) = step c (jet c u j) from rfl,contact_step (jet_bump hu c j) (jet_bump hu c k),neg_neg]
  rfl

theorem contact_even (hu : Bump s t u) (c : ℝ) (j n : ℕ) :
    contact s t c (jet c u j) (jet c u (j+n+n)) =
    (-1:ℂ)^n * (mass s t c (jet c u (j+n)) : ℂ) := by
  induction n generalizing j with
  | zero => rw [Nat.add_zero,pow_zero,one_mul,
      contact_diag (jet_bump hu c j).regular.continuous]
  | succ n ih =>
    rw [show j+(n+1)=j+1+n by omega, show j+1+n+(n+1)=j+1+n+n+1 by omega,
      jet_move hu,ih (j+1),pow_succ]
    ring

theorem mass_identity (hu : Bump s t u) (hc : c ≠ 0) :
    mass s t c u = 2 * (contact s t c u (fun r => path c r * step c u r)).im := by
  have H := contact_step hu (path_mul hu hc) c
  have hd : Bump s t (step c u) := (hu.raise c).slope
  rw [step_path hu hc,contact_add hu (path_mul hd hc)
    (bump_scale hu _),contact_scale,contact_diag hu.regular.continuous] at H
  have G := contact_star s t c u (fun r => path c r * step c u r)
  rw [contact_path] at G
  have G' := congrArg Complex.im G
  rw [Complex.conj_im,Complex.neg_im] at G'
  have H' := congrArg Complex.im H
  rw [Complex.neg_im,Complex.add_im,Complex.mul_im,Complex.neg_re,
    Complex.neg_im,Complex.I_im,Complex.I_re,Complex.ofReal_re,Complex.ofReal_im] at H'
  linarith

#print axioms contact_even
#print axioms mass_identity
end ADM.Quantum.HJ.TensorCubic.Loop
