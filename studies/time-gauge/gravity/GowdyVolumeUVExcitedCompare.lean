import GowdyVolumeUVExcitedBound

/-! # Strong comparison in the rotating frame

After cancellation of the diagonal oscillation, a transported label
tends to its initial value. The two terms containing the rapidly
varying phase are multiplied by the small second column entry. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open Weyl (phase)
open Complex (I)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

def comparison (w a b : ℝ) : Product.Op Oscillator :=
  (localOp w a b).trans (freeOp (w*(Real.exp a - Real.exp b))).symm

theorem comparison_ray (w a b : ℝ) (z : Labels) :
    comparison w a b (ray z) =
      squeezed ((solve w a).u b * z.val.1 +
        turn w a b * conj ((solve w a).v b) * z.val.2)
      (phase (-(w*(Real.exp a - Real.exp b))) * (solve w a).v b * z.val.1 +
        conj ((solve w a).u b) * z.val.2) := by
  rw [comparison,LinearIsometryEquiv.trans_apply,freeOp_adj,localOp_ray,
    freeOp_ray,labelStep_val,transport,turn]
  congr 1
  simp only
  rw [mul_add,← mul_assoc,← mul_assoc,← mul_assoc,← Weyl.phase_add,
    neg_add_cancel,Weyl.phase_zero,one_mul]

variable {ι : Type*} {l : Filter ι} {w a b : ι → ℝ} {T : ℝ}

private theorem phase_zero_limit (s : ι → ℝ) {v : ι → ℂ} (hv : Tendsto v l (𝓝 0)) :
    Tendsto (fun i => phase (s i) * v i) l (𝓝 0) := by
  refine squeeze_zero_norm (fun i => ?_) (by simpa only [norm_zero] using hv.norm)
  rw [norm_mul,Weyl.phase_norm,one_mul]

theorem comparison_ray_limit (hw : Tendsto (fun i => |w i|) l atTop)
    (ht : ∀ᶠ i in l, |a i| ≤ T ∧ |b i| ≤ T) (z : Labels) :
    Tendsto (fun i => comparison (w i) (a i) (b i) (ray z)) l (𝓝 (ray z)) := by
  have hu := solve_u_large hw ht
  have hv := solve_v_large hw ht
  have huc := (Complex.continuous_conj.tendsto _).comp hu
  have hvc := (Complex.continuous_conj.tendsto _).comp hv
  rw [map_one] at huc
  rw [map_zero] at hvc
  let t := fun i => w i * (Real.exp (a i) - Real.exp (b i))
  have h1 := (hu.mul_const z.val.1).add ((phase_zero_limit t hvc).mul_const z.val.2)
  have h2 := ((phase_zero_limit (fun i => -t i) hv).mul_const z.val.1).add
    (huc.mul_const z.val.2)
  rw [one_mul,zero_mul,add_zero] at h1
  rw [one_mul,zero_mul,zero_add] at h2
  simp only [comparison_ray]
  exact tendsto_squeezed h1 h2 z.property

theorem comparison_limit (hw : Tendsto (fun i => |w i|) l atTop)
    (ht : ∀ᶠ i in l, |a i| ≤ T ∧ |b i| ≤ T)
    {x : ι → Oscillator} {X : Oscillator} (hx : Tendsto x l (𝓝 X)) :
    Tendsto (fun i => comparison (w i) (a i) (b i) (x i)) l (𝓝 X) :=
  ray_tendsto_apply (A := fun i => comparison (w i) (a i) (b i))
    (B := LinearIsometryEquiv.refl ℂ Oscillator) (comparison_ray_limit hw ht) hx

theorem localOp_free_limit (hw : Tendsto (fun i => |w i|) l atTop)
    (ht : ∀ᶠ i in l, |a i| ≤ T ∧ |b i| ≤ T)
    {x : ι → Oscillator} {X : Oscillator} (hx : Tendsto x l (𝓝 X)) :
    Tendsto (fun i => ‖localOp (w i) (a i) (b i) (x i) -
      freeOp (w i*(Real.exp (a i) - Real.exp (b i))) X‖) l (𝓝 0) := by
  refine (tendsto_iff_norm_sub_tendsto_zero.mp (comparison_limit hw ht hx)).congr
    (fun i => ?_)
  let U := freeOp (w i*(Real.exp (a i) - Real.exp (b i)))
  rw [comparison,LinearIsometryEquiv.trans_apply,← U.norm_map, map_sub]
  rw [show U = _ from rfl,LinearIsometryEquiv.apply_symm_apply]

#print axioms comparison
#print axioms comparison_ray
#print axioms comparison_ray_limit
#print axioms comparison_limit
#print axioms localOp_free_limit

end ADM.Gowdy.VolumeUV
