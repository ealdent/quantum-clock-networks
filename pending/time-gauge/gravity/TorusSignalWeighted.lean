import TorusSignalRead
import TorusSignalPressure

/-! # A single pressure readout, calibrated for any nonconstant tensor site -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (s : ℝ) (j : Site)

def signal (j : Site) (A : Action) : ℝ := ∑ g, weights j g * read g j A

def amplitude := 4 * Real.exp (-(3*s)) * (Real.sqrt 2 / ρ.val) * (b.width j)^2

theorem amplitude_pos : 0 < amplitude b ρ s j := by
  have h := b.pos j
  have hρ := ρ.property
  unfold amplitude
  positivity

variable {s} {c : ℝ} (u : TorusAtlas.Atlas s c)

theorem weighted (i : Fin 2) :
    ∑ g, weights j g * third u.hw (s,0,0) (waveP b j i) (waveP b j i) (shearQ ρ g) =
      amplitude b ρ s j := by
  let L := third u.hw (s,0,0) (momentumDir j i) (momentumDir j i)
  have e : ∑ g, weights j g * L (TorusAtlas.weaken (0,TorusAtlas.shearUnit g,0)) =
      4 * Real.exp (-(3*s)) := by
    rw [← pressure u j i,← shearDir_sum,map_sum]
    simp only [map_smul,smul_eq_mul,L]
  rw [amplitude,← e,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro g _
  simp only [L,momentumDir,waveP,shearQ,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

def coefficient (g : Fin 5) := (third u.hw (s,0,0) (waveP b j 0) (waveP b j 0) (shearQ ρ g) +
    third u.hw (s,0,0) (waveP b j 1) (waveP b j 1) (shearQ ρ g))/2

theorem coefficients :
    ∑ g, weights j g * coefficient b ρ j u g = amplitude b ρ s j := by
  unfold coefficient
  simp_rw [← mul_div_assoc,mul_add]
  rw [← Finset.sum_div,Finset.sum_add_distrib,weighted,weighted]
  ring

theorem signal_limit {A : ℝ → Action}
    (h : ∀ g, Tendsto (fun m => read g j (A m) / m^3) (𝓝[>] 0)
        (𝓝 (coefficient b ρ j u g))) :
    Tendsto (fun m => signal j (A m) / m^3) (𝓝[>] 0) (𝓝 (amplitude b ρ s j)) := by
  rw [← coefficients b ρ j u]
  simp only [signal,Finset.sum_div,mul_div_assoc]
  exact tendsto_finset_sum _ fun g _ => (h g).const_mul _

#print axioms coefficients
#print axioms signal_limit
end ADM.Quantum.AntiWick.Infinite.Signal
