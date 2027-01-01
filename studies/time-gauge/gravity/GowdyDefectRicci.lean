import GowdyDefectFamily

/-! # The genuine Ricci tensor of the candidate limit -/
noncomputable section
namespace ADM.Gowdy.Defect
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 215000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 1250000
set_option maxRecDepth 2300


variable (A : ℝ) {t : ℝ}

theorem effective_smooth : Smooth2 (effective A) :=
  (low A).smooth_G.add (contDiffOn_const.mul (contDiffOn_fst.sub contDiffOn_snd))

theorem effective_t (z : ℝ × ℝ) (hz : 0 < z.1) :
    dt (effective A) z = dt (low A).G z + J A := by
  have h := ((low A).greg.t z hz).add (((hasDerivAt_id' z.1).sub_const z.2).const_mul (J A))
  rw [mul_one] at h
  exact h.deriv

theorem effective_x (z : ℝ × ℝ) (hz : 0 < z.1) :
    dx (effective A) z = dx (low A).G z - J A := by
  have h := ((low A).greg.x z hz).add (((hasDerivAt_id' z.2).const_sub z.1).const_mul (J A))
  rw [mul_neg,mul_one,← sub_eq_add_neg] at h
  exact h.deriv

theorem effective_secondary (z : ℝ × ℝ) (hz : 0 < z.1) :
    secondary (low A).q (effective A) z = 0 := by
  have ht := dt_congr (f:=dt (effective A)) (g:=fun w => dt (low A).G w + J A)
    (effective_t A) z hz
  have hx := dx_congr (f:=dx (effective A)) (g:=fun w => dx (low A).G w - J A)
    (effective_x A) z hz
  rw [secondary, ht.trans (((low A).greg.tt z hz).add_const _).deriv,
    hx.trans (((low A).greg.xx z hz).sub_const _).deriv]
  exact (low A).solves.secondary_eq (low A).regular z hz

/-- The covector dt - dx, in the chart order t, x, y, z. -/
def beam : Four → ℝ := ![1,-1,0,0]

theorem effective_ricci (z : ℝ × ℝ) (hz : 0 < z.1) (i j : Four) :
    Ric (low A).q (effective A) i j z = J A / (2*z.1) * beam i * beam j := by
  obtain ⟨hw,ht,hx⟩ := (low A).solves z hz
  rw [Ric_eq (low A).regular (effective_smooth A).regular z hz]
  unfold components
  simp only [effective_t A z hz,effective_x A z hz,ht,hx,hw,effective_secondary A z hz]
  fin_cases i <;> fin_cases j <;> simp [beam] <;> ring

def trace (φ γ : Field) (z : ℝ × ℝ) :=
  ∑ i : Four, ∑ j : Four, inverse φ γ i j z * Ric φ γ i j z

def einstein (φ γ : Field) (i j : Four) (z : ℝ × ℝ) :=
  Ric φ γ i j z - trace φ γ z * metric φ γ i j z / 2

theorem null (φ γ : Field) (z : ℝ × ℝ) :
    (∑ i : Four, ∑ j : Four, inverse φ γ i j z * beam i * beam j) = 0 := by
  simp [Fin.sum_univ_four,beam,inverse,diagonal,diagonalData]

theorem trace_zero (z : ℝ × ℝ) (hz : 0 < z.1) : trace (low A).q (effective A) z = 0 := by
  unfold trace
  simp only [effective_ricci A z hz]
  simp [Fin.sum_univ_four,beam,inverse,diagonal,diagonalData]

theorem effective_einstein (z : ℝ × ℝ) (hz : 0 < z.1) (i j : Four) :
    einstein (low A).q (effective A) i j z = A^2 / (4*z.1) * beam i * beam j := by
  rw [einstein,trace_zero A z hz,effective_ricci A z hz,J]
  ring

#print axioms effective_ricci
#print axioms null
#print axioms effective_einstein

end ADM.Gowdy.Defect
