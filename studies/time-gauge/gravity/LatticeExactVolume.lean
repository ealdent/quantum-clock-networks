import LatticeExactParam
import LatticeExactSmall

/-! # Uniform bounds for volume and its inverse -/
noncomputable section
namespace ADM.Quantum.LatticeExact
open TorusSpace Wheeler Filter LocalHessian
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

open LatticeLift
variable {h : Tensor R} {F G : ℝ → R}

def dens (h : Tensor R) (δ s : ℝ) := vol h (amp δ s)

theorem dens_sq (hh : Transverse h) :
    ∀ᶠ δ in 𝓝 (0:ℝ), Cost ((dens h δ)^2-1) (1/4) := by
  obtain ⟨b,hb⟩ := Cost.fixed (quadratic_trig hh)
  obtain ⟨d,hd⟩ := Cost.fixed (determinant_trig hh)
  have hlim : Tendsto (fun δ : ℝ => (|δ| * Real.exp 1)^2 * b +
      (|δ| * Real.exp 1)^3 * d) (𝓝 0) (𝓝 0) := by
    simpa using ((param_limit.pow 2).mul_const b).add ((param_limit.pow 3).mul_const d)
  filter_upwards [amp_near (square_remainder hh),
    hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with δ he hδ
  have eq : (dens h δ)^2-1 = (param δ)^2 * (fun _ => quadratic h) +
      (param δ)^3 * (fun _ => det h) := by
    funext s
    simp only [Pi.pow_apply,Pi.one_apply,Pi.sub_apply,Pi.mul_apply,Pi.add_apply]
    exact he s
  have h2 := Cost.mul (param_cost δ) (param_cost δ)
  have h3 := Cost.mul h2 (param_cost δ)
  rw [eq,pow_succ _ 2,sq]
  apply ((Cost.mul h2 hb).add (Cost.mul h3 hd)).mono
  exact le_trans (by ring_nf; exact le_rfl) hδ.le

theorem dens_small (hh : Transverse h) :
    ∀ᶠ δ in 𝓝 (0:ℝ), Cost (dens h δ-1) (1/4) := by
  filter_upwards [dens_sq hh] with δ hd
  exact cost_sqrt (fun s x => vol_pos _ _ _) hd

theorem Bounded.volume (hh : Transverse h) : Bounded (vol h) := by
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [dens_small hh] with δ hu
  have hz := hu.add Cost.one
  rw [sub_add_cancel] at hz
  exact hz.mono (by norm_num)

theorem Bounded.inverse (hh : Transverse h) : Bounded (inv h) := by
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [dens_small hh] with δ hu
  apply cost_rec hu
  rw [add_sub_cancel]
  funext s
  exact vol_inv h _

theorem Bounded.auxiliary (hh : Transverse h) : Bounded (aux h) := by
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [dens_small hh] with δ hu
  let b : Family := fun s => aux h (amp δ s)
  have hw : Cost ((1/2:ℝ) • (dens h δ-1)) (1/4) :=
    (Cost.scale hu _).mono (by norm_num)
  have he : (1+(1/2:ℝ) • (dens h δ-1))*((2:ℝ) • b) = 1 := by
    funext s
    apply eval_ext
    intro x
    have e := congrArg (eval x) (vol_aux h (amp δ s))
    simp only [b,dens,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Pi.mul_apply,
      Pi.one_apply,map_add,map_smul,map_sub,map_mul,map_one,smul_eq_mul] at e ⊢
    linarith
  have h2 := Cost.scale (cost_rec hw he) (1/2)
  rw [smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul] at h2
  exact h2.mono (by norm_num)

#print axioms dens_small
#print axioms Bounded.inverse
#print axioms Bounded.auxiliary

end ADM.Quantum.LatticeExact
