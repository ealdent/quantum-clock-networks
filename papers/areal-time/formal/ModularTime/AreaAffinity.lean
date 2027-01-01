import ModularTime.AreaOccupation

/-! Quadratic overlap with harmonic weights on classical records.
Each sector contains two subnormalized purifications. Retaining a
classical flag permits zero-probability histories. -/
noncomputable section
namespace ModularTime.Gowdy.Meter
open Finset Real
set_option maxHeartbeats 650000

structure Record where
  p : ℝ
  q : ℝ
  z : ℂ
  hp : 0 ≤ p
  hq : 0 ≤ q
  gram : ‖z‖^2 ≤ p*q

namespace Record
def mass (r : Record) := r.p + r.q
def aff (r : Record) := 2 * (‖r.z‖^2 / r.mass)
def diff (r : Record) := |r.p - r.q|

theorem nonneg (r : Record) : 0 ≤ r.mass := add_nonneg r.hp r.hq

theorem null (r : Record) (h : r.mass = 0) : r.p = 0 ∧ r.q = 0 ∧ ‖r.z‖ = 0 := by
  unfold mass at h
  have hp : r.p = 0 := by linarith only [r.hp,r.hq,h]
  have hq : r.q = 0 := by linarith only [r.hp,r.hq,h]
  have := r.gram
  rw [hp,zero_mul] at this
  exact ⟨hp,hq,by nlinarith⟩

theorem weight (r : Record) : 0 ≤ r.aff ∧ r.aff ≤ 2 * min r.p r.q := by
  refine ⟨mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) r.nonneg),?_⟩
  unfold aff
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  rcases r.nonneg.eq_or_lt with h|h
  · rw [← h,div_zero]
    exact le_min r.hp r.hq
  apply le_min
  · rw [div_le_iff₀ h]
    unfold mass
    linarith only [r.gram,sq_nonneg r.p]
  · rw [div_le_iff₀ h]
    unfold mass
    linarith only [r.gram,sq_nonneg r.q]

theorem residual (r : Record) : r.diff^2/r.mass + 2*r.aff ≤ r.mass := by
  unfold aff diff
  rw [sq_abs]
  rcases r.nonneg.eq_or_lt with h|h
  · simp [← h]
  field_simp
  unfold mass
  linarith only [r.gram]

variable {ι : Type*}

/-- Weighted Cauchy including the null records. -/
theorem ratio (s : Finset ι) (w b : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hz : ∀ i, w i = 0 → b i = 0) :
    (∑ i ∈ s, b i)^2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, b i^2/w i) := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => √(w i)) (fun i => b i/√(w i))
  have hh (i : ι) : √(w i) * (b i / √(w i)) = b i := by
    rcases (hw i).eq_or_lt with he|he
    · simp [hz i he.symm]
    have := Real.sqrt_pos.mpr he
    field_simp
  simpa only [hh,div_pow,Real.sq_sqrt (hw _)] using h

/-- Processing the tensor of the old memory with the output of a
fresh block only refines the old record. The overlap of normalized
block outputs is c and the local squared distance is 2 - 2 Re c. -/
theorem refine (r : Record) (s : Finset ι) (f : ι → Record) (c : ℂ) (hc : ‖c‖ ≤ 1)
    (hp : ∑ i ∈ s, (f i).p = r.p) (hq : ∑ i ∈ s, (f i).q = r.q)
    (hz : ∑ i ∈ s, (f i).z = r.z*c) :
    r.aff - ∑ i ∈ s, (f i).aff ≤ 2 * min r.p r.q * (2 - 2*c.re) := by
  have h1 : 1 - ‖c‖^2 ≤ 2 - 2*c.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    linarith only [sq_nonneg (c.re-1),sq_nonneg c.im]
  have h3 : r.aff * ‖c‖^2 ≤ ∑ i ∈ s, (f i).aff := by
    have ht := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s (fun i => (f i).z)) 2).trans
      (ratio s (fun i => (f i).mass) (fun i => ‖(f i).z‖) (fun i => (f i).nonneg)
        (fun i h => ((f i).null h).2.2))
    have hm : ∑ i ∈ s, (f i).mass = r.mass := by unfold mass; rw [sum_add_distrib,hp,hq]
    rw [hz,norm_mul,mul_pow,hm,mul_comm r.mass] at ht
    unfold aff
    rw [← mul_sum,mul_assoc,div_mul_eq_mul_div]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    rcases r.nonneg.eq_or_lt with h|h
    · rw [← h,div_zero]
      exact sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (f i).nonneg
    exact (div_le_iff₀ h).mpr ht
  have hw := r.weight
  have h4 : 0 ≤ 2 - 2*c.re := by
    linarith only [Complex.re_le_norm c,hc]
  linarith only [h3,mul_le_mul_of_nonneg_left h1 hw.1,mul_le_mul_of_nonneg_right hw.2 h4]

/-- Classical testing bound after any final common measurement. -/
theorem testing (s : Finset ι) (f : ι → Record)
    (hp : ∑ i ∈ s, (f i).p = 1) (hq : ∑ i ∈ s, (f i).q = 1) :
    ((∑ i ∈ s, (f i).diff)/2)^2 ≤ 1 - ∑ i ∈ s, (f i).aff := by
  have ht := ratio s (fun i => (f i).mass) (fun i => (f i).diff) (fun i => (f i).nonneg)
    (fun i h => by
      obtain ⟨a,b,_⟩ := (f i).null h
      simp [diff,a,b])
  have hr := sum_le_sum (s:=s) (fun i _ => (f i).residual)
  have hm : ∑ i ∈ s, (f i).mass = 2 := by unfold mass; rw [sum_add_distrib,hp,hq]; norm_num
  rw [sum_add_distrib,← mul_sum,hm] at hr
  rw [hm] at ht
  linarith only [ht,hr]

end Record
end ModularTime.Gowdy.Meter
