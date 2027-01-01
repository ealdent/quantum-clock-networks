import TorusOrbitEnergyMass

/-! # Physical positions, momenta and stiffness in each real Fourier block -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a}
  {d y z : ChartState} {x p : Slots} {L M : Differential} {i : Site} {b : Band}

open TorusAtlas (tone_apply)
def bandRead (x : Coord) : Band → Fin 2 → ℝ
  | .inl g => fun k => if k = 0 then x.1 g else 0
  | .inr i => fun k => coefficient x.2 (idx i k)

def lapWeight : Band → ℝ
  | .inl _ => 0
  | .inr i => siteFreq i ^ 2

theorem siteFreq_eq (i : Site) (k : Fin 2) : siteFreq i = K (idx i k) := rfl

theorem gradientMode_eval (x : Coord) (i : Index) :
    gradientMode i (weakCoord x) = K i * coefficient x.2 i := by
  rw [gradientMode,ContinuousLinearMap.smul_apply,smul_eq_mul,massMode_eval]

theorem stiff_wave (x : Coord) (i : Site) (k : Fin 2) :
    massForm gradientMode (weakCoord x) (weakCoord (wave i k)) =
      siteFreq i ^ 2 * coefficient x.2 (idx i k) := by
  rw [massForm_apply gradientMode_norm,tsum_eq_single (idx i k)]
  · rw [gradientMode_eval,gradientMode_eval,siteFreq_eq i k]
    have h : coefficient (wave i k).2 (idx i k) = 1 := by
      simp [coefficient,wave,tone_apply,(envelope_pos _).ne']
    rw [h]
    ring
  intro j hj
  rw [gradientMode_eval,gradientMode_eval]
  simp [coefficient,wave,tone_apply,hj]

theorem stiff_shear (x : Coord) (g : Fin 5) :
    massForm gradientMode (weakCoord x) (weakCoord (shearUnit g)) = 0 := by
  rw [massForm_apply gradientMode_norm]
  simp only [gradientMode_eval]
  simp [coefficient,shearUnit]

theorem stiff_band (x : Coord) (b : Band) (k : Fin 2) :
    fderiv ℝ stiffness (weakCoord x) (weakCoord (basisBand b k)) =
      2 * (lapWeight b * bandRead x b k) := by
  let v := weakCoord (basisBand b k)
  let y := weakCoord x
  have hs (q m : Coord) : massForm gradientMode q m = massForm gradientMode m q := by
    rw [massForm_apply gradientMode_norm,massForm_apply gradientMode_norm]
    exact tsum_congr fun j => mul_comm _ _
  have h : HasDerivAt (fun t : ℝ => stiffness (y+t • v)) (2*massForm gradientMode y v) 0 := by
    simpa [stiffness] using diagonal_deriv (massForm gradientMode) hs 2 y v
  have hp : HasDerivAt (fun t : ℝ => y+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  have hm := ((stiffness_smooth.contDiffAt (x:=y)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  refine (hm.unique h).trans (congrArg (2 * ·) ?_)
  cases b with
  | inl g =>
    by_cases h : k = 0
    · simpa [v,y,lapWeight,basisBand,h] using stiff_shear x g
    simp [v,lapWeight,basisBand,h]
  | inr i => exact stiff_wave x i k

theorem mass_shear (x : Coord) (g : Fin 5) :
    fderiv ℝ physicalMass (weakCoord x) (weakCoord (shearUnit g)) = 2 * x.1 g := by
  let v := weakCoord (shearUnit g)
  let y := weakCoord x
  have hp : HasDerivAt (fun t : ℝ => y+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  have hm := ((physicalMass_smooth.contDiffAt (x:=y)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  apply hm.unique
  have e (t : ℝ) : physicalMass (y+t • v) =
      physicalMass y + (2*x.1 g)*t + t^2 := by
    change physicalMass (weakCoord x+t • weakCoord (shearUnit g)) = _
    rw [← map_smul,← map_add,physicalMass_apply,show y = weakCoord x from rfl,physicalMass_apply]
    have hs : ∑ i, ((x+t • shearUnit g).1 i)^2 =
        (∑ i, (x.1 i)^2) + 2*x.1 g*t + t^2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g),
        ← Finset.add_sum_erase _ (fun i => x.1 i ^ 2) (Finset.mem_univ g)]
      have he : ∑ i ∈ Finset.univ.erase g, ((x+t • shearUnit g).1 i)^2 =
          ∑ i ∈ Finset.univ.erase g, x.1 i ^ 2 := by
        exact Finset.sum_congr rfl fun i hi => by
          simp [shearUnit,Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1]
      rw [he]
      simp [shearUnit]
      ring
    rw [hs,show (x+t • shearUnit g).2 = x.2 by simp [shearUnit]]
    ring
  change HasDerivAt (fun t : ℝ => physicalMass (y+t • v)) _ 0
  simp only [e]
  simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (2*x.1 g)).const_add
    (physicalMass y)).add ((hasDerivAt_id' (0:ℝ)).pow 2)

theorem mass_band (x : Coord) (b : Band) (k : Fin 2) :
    fderiv ℝ physicalMass (weakCoord x) (weakCoord (basisBand b k)) =
      2 * bandRead x b k := by
  cases b with
  | inl g =>
    by_cases h : k = 0
    · simpa [bandRead,basisBand,h] using mass_shear x g
    simp [bandRead,basisBand,h]
  | inr i => exact mass_wave x i k

#print axioms stiff_band
#print axioms mass_band
end ADM.Quantum.Osgood
