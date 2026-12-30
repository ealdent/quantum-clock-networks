import OrderTrace
import OrderKinetic

/-! # Scalar Euler action on the simultaneous eigenvectors -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

theorem rescalar_line (z : Q) : (fun t => rescalar t z) =ᶠ[𝓝 (0:ℝ)]
    (fun t => region.move z (vert (phi z)) (Real.exp t-1)) := by
  have h : Tendsto (fun t => Real.exp t-1) (𝓝 0) (𝓝 0) := by
    simpa only [Real.exp_zero,sub_self] using ((Real.continuous_exp.sub continuous_const).tendsto 0 :
      Tendsto (fun t => Real.exp t-1) (𝓝 0) (𝓝 (Real.exp 0 - 1)))
  filter_upwards [h.eventually (move_line z (0,phi z) (fun _ _ => rfl))] with t ht
  apply Subtype.ext
  change (rescalar t z).val = (region.move z (pack (0,phi z)) (Real.exp t-1)).val
  rw [ht]
  funext j
  cases j
  · change Real.exp t • phi z = phi z + (Real.exp t-1) • phi z
    rw [sub_smul,one_smul,add_sub_cancel]
  · change _ = _ + (Real.exp t-1) • (0:R)
    rw [smul_zero,add_zero]
    rfl

theorem unit_vertical (z : Q) (a : L) :
    region.calculus.value z ((dilation (sigma z)).S a) =
      2 * pairing (region.mom z a) (vert (phi z)) := by
  rw [(dilation _).value,dilation,vert_at,map_mul,map_mul,lapse_unit,mul_one,map_ofNat,read_scalar]
  change pairing (region.mom z a) (vert (2*phi z)) = _
  rw [vert_pair,vert_pair,two_mul,mul_add,map_add,two_mul]

theorem scalar_euler_tangent (z : Q) :
    TangentAction (fun t => rescalar t z) z (-2) (scalarDrift (sigma z)) := by
  intro a
  have e := (region.calculus.dval z (vert (phi z)) a).comp_of_eq 0
    ((hasDerivAt_id' (0:ℝ)).exp.sub_const 1) (by simp)
  simp only [Real.exp_zero,mul_one] at e
  have v : HasDerivAt (fun t => region.calculus.value (rescalar t z) a)
      (pairing (region.mom z a) (vert (phi z))) 0 :=
    e.congr_of_eventuallyEq ((rescalar_line z).fun_comp (fun y => region.calculus.value y a))
  refine ⟨_,v.ofReal_comp,fun p => ?_⟩
  rw [scalar_differentiates,LinearMap.smul_apply,w_smul,mult_apply,unit_vertical]
  push_cast
  ring

theorem scalar_seed (r : R) : scalarDrift r seed = 0 := by
  rw [scalarDrift,br_apply,mult_seed,kinetic_atom,kinetic_seed,map_zero,sub_zero]

theorem Joint.scalar {n l : ℤ} {p : Wave} (h : Joint n l p) (z : Q) :
    (scalarDrift (sigma z) p).val z = -2 * ((l:ℂ) * p.val z) := by
  refine (scalar_euler_tangent z).eval (rescalar_zero z) (scalar_seed _) p ?_
  have e (t : ℝ) : p.val (rescalar t z) = ex ((l:ℝ)*t)*p.val z := by
    rw [←rho_eval,h.2 t,w_smul,character,one_mul]
  simp only [e]
  simpa only [Complex.ofReal_intCast] using exp_deriv (l:ℝ) (p.val z)

#print axioms rescalar_line
#print axioms scalar_euler_tangent
#print axioms Joint.scalar
end Order

end ADM.Quantum.Response
