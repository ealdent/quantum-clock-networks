import TorusPressureShear

/-! # Wave labels displace both real quadratures by the same bounded factor -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Pressure
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

theorem project_coeff (ha : 0 < a) (j : Site) (k : Fin 2) (x : Slots) :
    envelope (idx j k) * (bound ha x).2 (idx j k) =
    wf a j x * (envelope (idx j 0) * x.2 j k) := by
  change envelope (idx j 0) * (wf a j x * x.2 j k) = _
  ring

theorem waveQ_eq (ha : 0 < a) (j : Site) (m : ℝ) (z : Labels) :
    siteAt j (bound ha (rawQ b ρ m z)) =
    m • ((wf a j (rawQ b ρ m z) * (sumLabel z j).re) • (b.width j)⁻¹ • wave j 0 +
         (wf a j (rawQ b ρ m z) * (diffLabel z j).im) • (b.width j)⁻¹ • wave j 1) := by
  have he := (LatticeAtlas.envelope_pos (idx j 0)).ne'
  simp only [siteAt,toneAt,project_coeff,smul_add,smul_smul]
  congr 1
  · congr 1
    simp [rawQ,mul_div_cancel₀ _ he]
    ring
  · congr 1
    simp [rawQ,mul_div_cancel₀ _ he]
    ring

theorem waveP_eq (ha : 0 < a) (j : Site) (m : ℝ) (z : Labels) :
    siteAt j (bound ha (rawP b ρ m z)) =
    m • ((wf a j (rawP b ρ m z) * (sumLabel z j).im) • b.width j • wave j 0 +
         (wf a j (rawP b ρ m z) * -(diffLabel z j).re) • b.width j • wave j 1) := by
  have he := (LatticeAtlas.envelope_pos (idx j 0)).ne'
  simp only [siteAt,toneAt,project_coeff,smul_add,smul_smul]
  congr 1
  · congr 1
    simp [rawP,mul_div_cancel₀ _ he]
    ring
  · congr 1
    simp [rawP,mul_div_cancel₀ _ he]
    ring

#print axioms waveQ_eq
#print axioms waveP_eq

end ADM.Quantum.TorusAtlas.Clip.Pressure
