import SliceContinuousApproxMeasured

/-! # The three incoming coordinate pulses at one common tilted jet -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair Cone Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {Ω : Type} [TopologicalSpace Ω]
variable {F : Ω → Frame} {z : Jet} {e : V} {l : Cov} {r : Tilt Ω}

private theorem mixed_gram {f : Frame} (ha : z ∈ f.dom)
    (he : f.n z = e) (u v : X) (t : ℝ) (l : Cov) :
    f.g z.1 ((slant z e l t).2 u) ((slant z e l t).2 v) =
      f.g z.1 (z.2 u) (z.2 v) - t^2 * l u * l v := by
  have h₁ : f.g z.1 e (z.2 v) = 0 := he ▸ f.orth z ha v
  have h₂ : f.g z.1 (z.2 u) e = 0 := by
    rw [f.sym z ha,← he,f.orth z ha]
  have h₃ : f.g z.1 e e = -1 := he ▸ f.unit z ha
  simp only [slant_apply,map_add,map_smul,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,h₁,h₂,h₃]
  ring

namespace Tilt.Realizes

theorem mixed (hr : r.Realizes F z e l) (b : Cov) (ξ : Ω) :
    l ((F ξ).up (slant z e l r.t) b) = b ((F ξ).up z l) / (r.f ξ)^2 := by
  let u := (F ξ).up (slant z e l r.t) b
  let v := (F ξ).up z l
  have hq := (F ξ).raise _ (hr.admissible ξ) b v
  change (F ξ).g z.1 ((slant z e l r.t).2 u) ((slant z e l r.t).2 v) = b v at hq
  have h₁ : (F ξ).g z.1 (z.2 u) (z.2 v) = l u := by
    rw [(F ξ).sym z (hr.base ξ)]
    exact (F ξ).raise z (hr.base ξ) l u
  rw [mixed_gram (hr.base ξ) (hr.normal ξ),h₁] at hq
  apply (eq_div_iff (pow_ne_zero 2 (r.pos ξ).ne')).mpr
  rw [r.square,hr.initial]
  change l u * (1-r.t^2*l v) = b v
  linear_combination hq

end Tilt.Realizes

/-- The symbol for an arbitrary incoming covector b, with the original
outgoing spatial reading l fixed. -/
def Tilt.mixedSymbol (r : Tilt Ω) (F : Ω → Frame) (z : Jet) (l b : Cov)
    (hb : Continuous (fun ξ => b ((F ξ).up z l))) : C(Ω,ℝ) :=
  ⟨fun ξ => -(r.t^2) * b ((F ξ).up z l) / (r.f ξ)^3,
    (continuous_const.mul hb).div (r.f.continuous.pow 3) fun ξ => pow_ne_zero _ (r.pos ξ).ne'⟩

namespace Tilt.Realizes

variable (hr : r.Realizes F z e l)
include hr in
theorem mixedSymbol_apply (b : Cov) (hb : Continuous (fun ξ => b ((F ξ).up z l))) (ξ : Ω) :
    r.mixedSymbol F z l b hb ξ =
      -(r.t^2) * (l ((F ξ).up (slant z e l r.t) b) / r.f ξ) := by
  rw [hr.mixed]
  change -(r.t^2) * b ((F ξ).up z l) / (r.f ξ)^3 = _
  ring

theorem mixed_raw {ι : Type} [Fintype ι] (σ : ι → Ω) (i₀ : ι)
    (k : Fin 3) (hk : Continuous (fun ξ => Sample.Binary.coord k ((F ξ).up z l)))
    (i j : ι) :
    let a := r.mixedSymbol F z l (Sample.Binary.coord k) hk
    r.t^2 * Accuracy.raw (hr.test σ i₀ k) (i,j) =
      (r.f*a) (σ j) - r.f (σ i) * a (σ j) := by
  have ha := hr.adapted (σ i₀)
  dsimp only [test,Accuracy.raw,Function.comp_apply,ContinuousLinearMap.comp_apply]
  rw [ha.proj_slant,ha.proj_slant,ContinuousMap.mul_apply,hr.mixedSymbol_apply]
  let Z := slant z e l r.t
  let b := Sample.Binary.coord k
  have hx : l (Sample.Binary.cross (F (σ j)) (F (σ i)) Z b) =
      r.f (σ i) / r.f (σ j) * l ((F (σ j)).up Z b) := by
    change l (Sample.Binary.ratio (F (σ j)) (F (σ i)) Z • (F (σ j)).up Z b) = _
    rw [map_smul,smul_eq_mul,hr.ratio]
  rw [hx]
  field_simp [(r.pos (σ j)).ne']
  ring

#print axioms mixed_raw
#print axioms mixed
#print axioms mixedSymbol_apply
end Tilt.Realizes
end ADM.Slice.ContinuousMeter
