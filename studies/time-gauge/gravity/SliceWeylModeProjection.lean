import SliceWeylModeTT

/-! # Electric and magnetic components, before imposing the equations of motion -/
noncomputable section
namespace ADM.Slice.Tidal.Mode
open Quantum Filter Set
open scoped Real Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open LatticeTT (Lattice TT freqSq turn)
variable {p : Lattice} {A : Tensor ℝ}

theorem electric_wave (h : TT p A) (x y z S C : ℝ) :
    electric (linear (waveDD p A x y z S C)) = ((freqSq p*x-z)*S/4) • A := by
  funext i j
  rw [electric,linear,weyl,wave_scalar h,wave_ricci h]
  simp [curvature,kul,waveDD,outer,scalarDD,lifted,flat,sign]
  ring

theorem magnetic_wave (h : TT p A) (x y z S C : ℝ) :
    magnetic (linear (waveDD p A x y z S C)) = (y*C/2) • turn p A := by
  have hm (j k l : I) :
      linear (waveDD p A x y z S C) (some k) (some l) (some j) none =
        y*C*((p k:ℝ)*A l j - (p l:ℝ)*A k j)/2 := by
    rw [linear,weyl,wave_scalar h,wave_ricci h]
    simp [curvature,kul,waveDD,outer,scalarDD,lifted,flat]
    ring
  funext i j
  simp only [magnetic,hm,turn,Pi.smul_apply,smul_eq_mul]
  fin_cases i <;> simp <;> ring

theorem electric_scale (s : ℝ) (W : Four) : electric (s • W) = s • electric W := rfl

theorem magnetic_scale (s : ℝ) (W : Four) : magnetic (s • W) = s • magnetic W := by
  funext i j
  fin_cases i <;> simp [magnetic] <;> ring

/-- Converting the all-lowered linear response (factor a²) to background
orthonormal components (four factors of a⁻¹). -/
theorem tetrad {a : ℝ} (ha : a ≠ 0) (D : Four) :
    (a⁻¹)^4 • (a^2 • linear D) = (a^2)⁻¹ • linear D := by
  rw [smul_smul,show (a⁻¹)^4 * a^2 = (a^2)⁻¹ by field_simp]

#print axioms electric_wave
#print axioms magnetic_wave
#print axioms tetrad
end ADM.Slice.Tidal.Mode
