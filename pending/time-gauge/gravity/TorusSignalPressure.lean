import TorusSignalInjection
import TorusSignalSecond
import TorusAtlasAnalytic

/-! # Force on the homogeneous shear from one arbitrary momentum site -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site idx)
open TorusAtlas (weaken includeFinite)
open LatticeChart (unitCoord)
open TorusModuli (Hom Input)
variable {s c : ℝ} {S : Finset Site}
open LatticeShear (shear_probe unit_norm unit_planar)
open TorusModuli (uniform_project field_wave)
variable (u : TorusAtlas.Atlas s c)

def weights (j : Site) : Hom := TorusModuli.project (LatticeShear.shear j.1.val)

theorem finite_force (v : TorusModuli.Chart S s c) (i : ↥S) (b : Fin 2) :
    Tendsto (fun t : ℝ => fderiv ℝ v.H (s,0,t • ((0,unitCoord i b) : TorusModuli.Coord S))
        (0,(weights i.val,0),0) / t^2)
      (𝓝[≠] 0) (𝓝 (2 * Real.exp (-(3*s)))) := by
  have he := v.shear_gradient v.near.self_of_nhds (weights i.val) (0,unitCoord i b)
  rw [weights,uniform_project (shear_probe (TensorForm.forward_ne i.val.1.property)),
    field_wave,(unit_planar i b).bending,two_mul,map_add,unit_norm] at he
  simpa only [weights,show (1:ℝ)+1 = 2 by norm_num,mul_comm] using he

theorem inject_derivative (v : TorusModuli.Chart S s c) :
    ∀ᶠ e : Input S in 𝓝 (s,0,0), ∀ x : Input S,
      fderiv ℝ v.H e x = fderiv ℝ u.hw (inject S e) (inject S x) := by
  have h₁ : Tendsto (includeFinite S) (𝓝 (s,0,0)) (𝓝 (s,0,0)) := by
    simpa only [include_origin] using (includeFinite S).continuous.tendsto (s,0,0)
  have h₂ : Tendsto (inject S) (𝓝 (s,0,0)) (𝓝 (s,0,0)) := by
    simpa only [inject_origin] using (inject S).continuous.tendsto (s,0,0)
  filter_upwards [v.near,h₁.eventually u.near,h₂.eventually u.near] with e hv hu hw
  intro x
  rw [← u.finite_derivative v hu hv]
  have hd := (u.analytic_hw hw).differentiableAt.hasFDerivAt.comp e (inject S).hasFDerivAt
  exact DFunLike.congr_fun hd.fderiv x

theorem force (j : Site) (b : Fin 2) :
    Tendsto (fun t : ℝ => fderiv ℝ u.hw (((s,0,0) : TorusAtlas.State) + t • momentumDir j b)
        (shearDir (weights j)) / t^2)
      (𝓝[≠] 0) (𝓝 (2 * Real.exp (-(3*s)))) := by
  let S : Finset Site := {j}
  let i : ↥S := ⟨j,by simp [S]⟩
  obtain ⟨v⟩ := TorusModuli.chart_exists S s u.branch
  let e : ℝ → Input S := fun t => (s,0,t • ((0,unitCoord i b) : TorusModuli.Coord S))
  have h : Tendsto e (𝓝[≠] 0) (𝓝 (s,0,0)) := by
    have he : Continuous e := by unfold e; fun_prop
    simpa [e] using (he.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  refine (finite_force v i b).congr' ?_
  filter_upwards [h.eventually (inject_derivative u v)] with t ht
  change fderiv ℝ v.H (e t) (0,(weights i.val,0),0) / t^2 = _
  have ee : e t = (s,0,0) + t • ((0,0,(0,unitCoord i b)) : Input S) := by
    simp [e,Prod.smul_mk,Prod.mk_add_mk]
  rw [ht,inject_shear,ee,map_add,map_smul,inject_origin,inject_momentum]

theorem pressure (j : Site) (b : Fin 2) :
    third u.hw (s,0,0) (momentumDir j b) (momentumDir j b) (shearDir (weights j)) =
      4 * Real.exp (-(3*s)) := by
  have hs : ContDiffAt ℝ 3 u.hw (s,0,0) := (u.analytic_hw u.near.self_of_nhds).contDiffAt
  rw [third_of_force hs (force u j b)]
  ring

#print axioms force
#print axioms pressure
end ADM.Quantum.AntiWick.Infinite.Signal
