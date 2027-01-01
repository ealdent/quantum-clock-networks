import GowdyVolumeUnitaryCore

/-! # Linearity after reconciling different bandwidths -/
noncomputable section
namespace ADM.Gowdy.VolumeUnitary
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open VolumeChart VolumeCurrent
open scoped InnerProductSpace ENNReal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F) {x z : Kin E} {R : ℝ}

theorem pair_add (R : ℝ) (x z y w : Kin E) (c b : ℝ) :
    pair G R (x+y) (z+w) c b = pair G R x z c b + pair G R y w c b := by
  simp only [pair,VolumeChart.f,VolumeChart.g,map_add,smul_add]
  rfl

theorem pair_smul (R : ℝ) (x z : Kin E) (c b : ℝ) (d : ℂ) :
    pair G R (d • x) (d • z) c b = d • pair G R x z c b := by
  simp only [pair,VolumeChart.f,VolumeChart.g,map_smul]
  rw [smul_comm (Real.sqrt α : ℂ) d]
  rfl

theorem onCore_add (c : ℝ) (v u : core (E := E)) :
    onCore G c (v+u) = onCore G c v + onCore G c u := by
  obtain ⟨z,hz,R,hR,hx,hb⟩ := v.property
  obtain ⟨w,hw,S,_,hy,hd⟩ := u.property
  have hD : 0 ≤ max R S := le_max_of_le_left hR
  have ax := band_mono (le_max_left R S) hx
  have az := band_mono (le_max_left R S) hb
  have ay := band_mono (le_max_right R S) hy
  have aw := band_mono (le_max_right R S) hd
  apply Lp.ext
  filter_upwards [onCore_ae G c v hD hz ax az,onCore_ae G c u hD hw ay aw,
    onCore_ae G c (v+u) hD (times_add hz hw) (band_add ax ay) (band_add az aw),
    Lp.coeFn_add (onCore G c v) (onCore G c u)] with b h₁ h₂ h₃ h₄
  rw [h₃,h₄,Pi.add_apply,h₁,h₂]
  exact pair_add G _ _ _ _ _ _ _

theorem onCore_smul (c : ℝ) (d : ℂ) (v : core (E := E)) :
    onCore G c (d • v) = d • onCore G c v := by
  obtain ⟨z,hz,R,hR,hx,hb⟩ := v.property
  apply Lp.ext
  filter_upwards [onCore_ae G c v hR hz hx hb,
    onCore_ae G c (d • v) hR (times_smul d hz) (band_smul d hx) (band_smul d hb),
    Lp.coeFn_smul d (onCore G c v)] with b h₁ h₂ h₃
  rw [h₂,h₃,Pi.smul_apply,h₁]
  exact pair_smul G _ _ _ _ _ _

def traceCore (c : ℝ) : core (E := E) →ₗᵢ[ℂ] Kin (Fibre E F) where
  toFun := onCore G c
  map_add' := onCore_add G c
  map_smul' := onCore_smul G c
  norm_map' := onCore_norm G c

#print axioms pair_add
#print axioms pair_smul
#print axioms onCore_add
#print axioms onCore_smul
#print axioms traceCore

end ADM.Gowdy.VolumeUnitary
