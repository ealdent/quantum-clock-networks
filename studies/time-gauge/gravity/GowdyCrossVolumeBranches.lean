import GowdyCrossVolumeSpeed

/-! # Solve the clock constraint including its exceptional edge -/
noncomputable section
namespace ADM.Gowdy.Cross.VolumeForm
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Real
variable {P C D E k l : ℝ}

/-- Energy E is minus the momentum of log area. Squaring away
the denominator is legitimate only away from zero scale. -/
def polynomial (P C E k : ℝ) := 3*k^2/4 - (P-E)*k - C

def root (P C E s : ℝ) := 2/3 * (P-E+s*√((P-E)^2+3*C))

theorem energy_equation (hk : k ≠ 0) :
    reducedEnergy P C k = E ↔ polynomial P C E k = 0 := by
  have h : polynomial P C E k = k * (E-reducedEnergy P C k) := by
    unfold polynomial reducedEnergy
    field_simp
    ring
  rw [h,mul_eq_zero,or_iff_right hk,sub_eq_zero,eq_comm]

theorem factor (hC : 0 ≤ C) (P E k : ℝ) :
    polynomial P C E k = 3/4 * (k-root P C E 1)*(k-root P C E (-1)) := by
  have h := sq_sqrt (show 0 ≤ (P-E)^2+3*C by positivity)
  unfold polynomial root
  linear_combination (1/3) * h

theorem roots (hC : 0 ≤ C) (hk : k ≠ 0) :
    reducedEnergy P C k = E ↔ k = root P C E 1 ∨ k = root P C E (-1) := by
  rw [energy_equation hk,factor hC]
  simp [mul_eq_zero,sub_eq_zero]

theorem root_signs (hC : 0 < C) (P E : ℝ) :
    0 < root P C E 1 ∧ root P C E (-1) < 0 := by
  have h : |P-E| < √((P-E)^2+3*C) := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_lt_sqrt (by positivity) (by linarith)
  unfold root
  constructor <;> linarith [le_abs_self (P-E),neg_le_abs (P-E)]

theorem two_orientations (hC : 0 < C) (P E : ℝ) :
    (∃! k : ℝ, 0 < k ∧ reducedEnergy P C k = E) ∧
    (∃! k : ℝ, k < 0 ∧ reducedEnergy P C k = E) := by
  obtain ⟨hp,hn⟩ := root_signs hC P E
  constructor
  · refine ⟨_,⟨hp,(roots hC.le hp.ne').mpr (Or.inl rfl)⟩,?_⟩
    rintro k ⟨hk,he⟩
    exact ((roots hC.le hk.ne').mp he).resolve_right (ne_of_gt (hn.trans hk))
  · refine ⟨_,⟨hn,(roots hC.le hn.ne).mpr (Or.inr rfl)⟩,?_⟩
    rintro k ⟨hk,he⟩
    exact ((roots hC.le hk.ne).mp he).resolve_left (ne_of_lt (hk.trans hp))

theorem zero_wave (hk : k ≠ 0) :
    reducedEnergy P 0 k = E ↔ k = 4/3*(P-E) ∧ E ≠ P := by
  simp only [reducedEnergy,mul_zero,add_zero]
  constructor
  · intro h
    exact ⟨by linarith,fun e => hk (by linarith)⟩
  · rintro ⟨h,_⟩
    linarith

#print axioms energy_equation
#print axioms factor
#print axioms roots
#print axioms root_signs
#print axioms two_orientations
#print axioms zero_wave

end ADM.Gowdy.Cross.VolumeForm
