import TorusAtlasRates
import LatticeChartLinearMixed

/-! # The principal growth rate is inherited from the exact ADM Hamiltonian -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
variable {s c t : ℝ} {d : State}

open LatticeChart (unitCoord line line_zero has_line)
open LatticeTT (freqSq)
variable {S : Finset Site} (u : Atlas s c)

def wavesIn (S : Finset Site) : LatticeChart.Input S →L[ℝ] State :=
  (includeFinite S).comp TorusModuli.embed

theorem wavesIn_apply (e : LatticeChart.Input S) :
    wavesIn S e = (e.1,liftCoord S (0,e.2.1),liftCoord S (0,e.2.2)) := rfl

@[simp] theorem wavesIn_base (S : Finset Site) (s : ℝ) :
    wavesIn S (s,0,0) = (s,0,0) := by
  change (s,liftCoord S 0,liftCoord S 0) = _
  rw [map_zero]

theorem wavesIn_unit (i : ↥S) (b : Fin 2) :
    wavesIn S (0,unitCoord i b,0) = (0,wave i.val b,0) := by
  rw [wavesIn_apply,lift_wave i.property]
  simp only [Prod.mk_zero_zero,map_zero]

/-- Local equality with a finite wave chart through the sheared chart.
Only the selected finite section needs its own local comparison radius. -/
theorem Atlas.wave_germ (v : LatticeChart.Chart S s c) :
    ∀ᶠ y in 𝓝 ((s,0,0) : LatticeChart.Input S), ∀ w : LatticeChart.Input S,
      fderiv ℝ u.H (wavesIn S y) (wavesIn S w) = fderiv ℝ v.H y w := by
  obtain ⟨m⟩ := TorusModuli.chart_exists S s u.branch
  have he : Tendsto (wavesIn S) (𝓝 ((s,0,0) : LatticeChart.Input S)) (𝓝 (s,0,0)) := by
    simpa only [wavesIn_base] using (wavesIn S).continuous.tendsto (s,0,0)
  have hm : Tendsto TorusModuli.embed (𝓝 ((s,0,0) : LatticeChart.Input S)) (𝓝 (s,0,0)) := by
    simpa only [TorusModuli.embed_apply,Prod.mk_zero_zero] using
      (TorusModuli.embed (S:=S)).continuous.tendsto (s,0,0)
  have g : u.H ∘ wavesIn S =ᶠ[𝓝 ((s,0,0) : LatticeChart.Input S)] v.H := by
    filter_upwards [he.eventually u.near,hm.eventually m.near,v.near] with y a b h
    exact (u.restriction m a b).2.2.2.trans (m.H_embed v b h)
  filter_upwards [he.eventually u.near,eventually_eventually_nhds.mpr g] with y a eq w
  have r := Filter.EventuallyEq.fderiv_eq (𝕜:=ℝ)
    (show u.H ∘ wavesIn S =ᶠ[𝓝 y] v.H from eq)
  rw [fderiv_comp y (u.analytic_H a).differentiableAt (wavesIn S).differentiableAt,
    (wavesIn S).fderiv] at r
  exact DFunLike.congr_fun r w

theorem Atlas.force_slope (i : Site) (b : Fin 2) :
    HasDerivAt (fun a : ℝ => u.force (s,a • wave i b,0) (wave i b))
      (-(-4/c) * (Real.exp s * freqSq i.1.val / 2)) 0 := by
  let S : Finset Site := {i}
  let j : ↥S := ⟨i,Finset.mem_singleton_self _⟩
  let x := unitCoord j b
  let w : LatticeChart.Input S := (0,x,0)
  obtain ⟨v⟩ := LatticeChart.chart_exists S s u.branch
  have hv := v.near.self_of_nhds
  have hs := v.slope_partial hv w w
  change HasDerivAt _ (fderiv ℝ (fderiv ℝ v.H) (s,0,0) (0,x,0) (0,x,0)) 0 at hs
  have h1 : x j b = 1 := by simp [x,unitCoord]
  rw [v.hessian_vertical hv,show x = unitCoord j b from rfl,LatticeChart.cross_x] at hs
  dsimp only at hs
  rw [show unitCoord j b j b = 1 from h1,mul_one] at hs
  have hL := (has_line ((s,0,0) : LatticeChart.Input S) w).continuousAt.tendsto
  rw [line_zero] at hL
  refine (hs.const_mul (-(-4/c))).congr_of_eventuallyEq ?_
  filter_upwards [hL.eventually (u.wave_germ v)] with a ha
  have e : wavesIn S w = (0,wave i b,0) := wavesIn_unit j b
  rw [Atlas.force,← ha w,line,map_add,map_smul,wavesIn_base,e]
  simp

#print axioms Atlas.wave_germ
#print axioms Atlas.force_slope
end ADM.Quantum.TorusAtlas
