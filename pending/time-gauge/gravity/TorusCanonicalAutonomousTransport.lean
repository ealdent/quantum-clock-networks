import TorusCanonicalAutonomousLaplacian
/-! # Exact action of the autonomous Hamiltonian -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {ι κ : Type} [Fintype ι] {A : ι → Type} [∀ i, Fintype (A i)]
    {m : Program A κ} {V : Pathway A} {idx : ℕ → ι}
variable {d : ℕ}

def spread (V : Pathway A) (x : System) (u : ι → ℂ) : Book A :=
  WithLp.toLp 2 (fun i => u i • V i x)

omit [Fintype ι] in
theorem spread_at (V : Pathway A) (x : System) (u : ι → ℂ) (i : ι) :
    spread V x u i = u i • V i x := rfl

theorem spread_norm (V : Pathway A) (x : System) (u : ι → ℂ) :
    ‖spread V x u‖^2 = (∑ i, ‖u i‖^2) * ‖x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Finset.sum_mul]
  simp only [spread_at,norm_smul,LinearIsometry.norm_map,mul_pow]

theorem spread_form [Fintype κ] (hv : Solves m V) (z : Book A)
    (x : System) (u : ι → ℂ) :
    ⟪z,constraint m (spread V x u)⟫_ℂ =
      ∑ e, (u (m.link e).dst - u (m.link e).src) *
        (⟪z (m.link e).dst,V (m.link e).dst x⟫_ℂ -
          ⟪z (m.link e).src,V (m.link e).src x⟫_ℂ) := by
  rw [constraint,ContinuousLinearMap.sum_apply,inner_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    Link.error_at,Link.error_at,spread_at,spread_at,map_smul,← hv.next,← sub_smul,
    inner_smul_right,inner_sub_left,hv.next e]
  rw [LinearIsometry.inner_map_map]

omit [Fintype ι] in
theorem cube_action (hv : Solves m V) (h : Route m idx)
    (x : System) (u : Face d → ℂ) :
    constraint (cube h d) (spread (stages V idx d) x u) =
    spread (stages V idx d) x (fun S => 2 * laplace u S) := by
  refine ext_inner_left ℂ fun z => ?_
  rw [spread_form (hv.cube h d),PiLp.inner_apply]
  simp_rw [spread_at,inner_smul_right]
  exact edge_sum u (fun S => ⟪z S,stages V idx d S x⟫_ℂ)

#print axioms spread_at
#print axioms spread_norm
#print axioms spread_form
#print axioms cube_action

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
