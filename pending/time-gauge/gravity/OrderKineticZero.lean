import OrderKineticBase
import HJDirectional

/-! # A negative scalar degree cannot survive continuity at the zero field -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

theorem scalar_line_deriv (p : Wave) (z : Q) :
    HasDerivAt (fun t : ℝ => p.val (fixed z (t • phi z)))
      ((Oscillation.directional (vert (phi z)) p).val (fixed z 0)) 0 := by
  apply (Oscillation.directional_deriv (vert (phi z)) p (fixed z 0)).congr_of_eventuallyEq
  filter_upwards [move_line (fixed z 0) (0,phi z) (fun _ _ => rfl)] with t h
  apply congrArg p.val
  apply Subtype.ext
  change (fixed z (t • phi z)).val =
    (region.move (fixed z 0) (pack (0,phi z)) t).val
  rw [h]
  funext j
  rcases j with _ | ⟨i,j⟩
  · change t • phi z = (0:R) + t • phi z
    rw [zero_add]
  · change (g z).q i j = (g z).q i j + t • (0:R)
    rw [smul_zero,add_zero]

theorem scalar_to_zero (p : Wave) (z : Q) :
    Tendsto (fun t : ℝ => (rho (-t) p).val z) atTop (𝓝 (p.val (fixed z 0))) := by
  have h : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have e := (scalar_line_deriv p z).continuousAt.tendsto.comp h
  simpa only [Function.comp_def,zero_smul,rho_at] using e

theorem negative_zero {l : ℤ} {p : Wave} (h : Eigen rho 1 l p) (k : l < 0) : p = 0 := by
  apply Subtype.ext
  funext z
  have e := (ex_decay (show (l:ℝ) < 0 by exact_mod_cast k)).mul (scalar_to_zero p z)
  have q (t : ℝ) : ex (l*t) * (rho (-t) p).val z = p.val z := by
    rw [h,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,character,one_mul,
      ← mul_assoc,ex_add,mul_neg,add_neg_cancel,ex_zero,one_mul]
  simp only [q,zero_mul] at e
  exact tendsto_nhds_unique tendsto_const_nhds e

theorem degree_zero_at {p : Wave} (h : Eigen rho 1 0 p) (z : Q) :
    p.val z = p.val (fixed z 0) := by
  have e := scalar_to_zero p z
  simp only [h _,char_const,one_smul] at e
  exact tendsto_nhds_unique tendsto_const_nhds e

#print axioms scalar_line_deriv
#print axioms scalar_to_zero
#print axioms negative_zero
#print axioms degree_zero_at

end ADM.Quantum.Response.Order
