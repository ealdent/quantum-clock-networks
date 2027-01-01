import TorusPacketGrid

/-! # Approximation of a finite section by a rational neutral packet -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


theorem rounded_bounds (z : Mode S → ℂ) {q : ℕ} (hq : 0 < q) (i : Mode S) :
    ‖z i‖^2 - 1/(q:ℝ) ≤ (rounded z q i : ℝ)/q ∧ (rounded z q i : ℝ)/q ≤ ‖z i‖^2 := by
  have hp : 0 < (q:ℝ) := by positivity
  constructor
  · rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hp,mul_comm]
    exact (Nat.lt_floor_add_one _).le
  · rw [div_le_iff₀ hp,mul_comm]
    exact Nat.floor_le (by positivity)

theorem rounded_limit (z : Mode S → ℂ) (i : Mode S) :
    Tendsto (fun q : ℕ => (rounded z q i : ℝ)/q) atTop (𝓝 (‖z i‖^2)) := by
  have hl := tendsto_const_nhds (x:=‖z i‖^2) |>.sub tendsto_one_div_atTop_nhds_zero_nat
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with q hq using (rounded_bounds z hq i).1
  · filter_upwards [eventually_gt_atTop 0] with q hq using (rounded_bounds z hq i).2

theorem defect_eq (z : Mode S → ℂ) (q : ℕ) (j : I) :
    (defect z q j : ℝ) / q = ∑ i, ((rounded z q i : ℝ)/q) * TorusQuantum.component j i := by
  simp only [defect,raw,map_sum,map_nsmul,nsmul_eq_mul,Int.cast_sum,Int.cast_mul,
    Int.cast_natCast,charge_cast,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [TorusQuantum.momentum,Multiset.map_singleton,Multiset.sum_singleton]
  ring

theorem defect_limit (α : Labels) (S : Finset Site) (j : I) :
    Tendsto (fun q : ℕ => (defect (α ∘ embed S) q j : ℝ)/q) atTop (𝓝 (drift α S j)) := by
  simp_rw [defect_eq,drift]
  exact tendsto_finset_sum _ fun i _ => (rounded_limit (α ∘ embed S) i).mul_const _

def cost (α : Labels) (S : Finset Site) : ℝ := ∑ j, |drift α S j|

def fee (z : Mode S → ℂ) (q : ℕ) : ℝ := ∑ j, |(defect z q j : ℝ)/q|

theorem Balanced.cost_zero {α : Labels} (ha : Balanced α) :
    Tendsto (cost α) atTop (𝓝 0) := by
  simpa only [cost,abs_zero,Finset.sum_const_zero] using
    tendsto_finset_sum Finset.univ (fun j _ => (ha.drift_zero j).abs)

theorem fee_limit (α : Labels) (S : Finset Site) :
    Tendsto (fee (α ∘ embed S)) atTop (𝓝 (cost α S)) :=
  tendsto_finset_sum _ fun j _ => (defect_limit α S j).abs

theorem correction_bounds (hS : HasAxes S) (z : Mode S → ℂ) {q : ℕ} (hq : 0 < q)
    (i : Mode S) : ‖z i‖^2 - 1/(q:ℝ) ≤ ((corrected hS z q).count i : ℝ)/q ∧
      ((corrected hS z q).count i : ℝ)/q ≤ ‖z i‖^2 + fee z q := by
  rw [corrected,Multiset.count_add,count_raw,Nat.cast_add,add_div]
  obtain ⟨hl,hu⟩ := rounded_bounds z hq i
  refine ⟨hl.trans (le_add_of_nonneg_right (by positivity)),add_le_add hu ?_⟩
  have hb : ((repair hS (defect z q)).count i : ℝ) ≤
      ∑ j, ((defect z q j).natAbs : ℝ) := by exact_mod_cast count_repair hS (defect z q) i
  apply (div_le_div_of_nonneg_right hb (Nat.cast_nonneg q)).trans
  simp only [Finset.sum_div,fee,Int.cast_natAbs,Int.cast_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q)]
  exact le_rfl

def phase (y : ℂ) := if y = 0 then (1 : ℂ) else ‖y‖⁻¹ • y

@[simp] theorem phase_unit (y : ℂ) : ‖phase y‖ = 1 := by
  by_cases hy : y = 0
  · simp [phase,hy]
  · simp [phase,hy,norm_ne_zero_iff.mpr hy]

theorem radial_phase (y : ℂ) : ‖y‖ • phase y = y := by
  by_cases hy : y = 0
  · simp [hy]
  · rw [phase,if_neg hy,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy),one_smul]

theorem phase_close {δ u : ℝ} {y : ℂ} (hd : 0 < δ) (hu : 0 ≤ u)
    (hlo : ‖y‖^2 - δ^2 < u) (hhi : u < ‖y‖^2 + δ^2) :
    ‖Real.sqrt u • phase y - y‖ < δ := by
  have he : Real.sqrt u • phase y - y = (Real.sqrt u - ‖y‖) • phase y := by
    rw [sub_smul,radial_phase]
  rw [he,norm_smul,phase_unit,mul_one,Real.norm_eq_abs,abs_lt]
  have hs := Real.sq_sqrt hu
  have hn := Real.sqrt_nonneg u
  have hx := norm_nonneg y
  constructor
  · by_contra! hh
    nlinarith [mul_nonneg hn hd.le,
      sq_le_sq₀ (by positivity : 0 ≤ Real.sqrt u + δ) hx |>.mpr (by linarith)]
  · by_contra! hh
    nlinarith [mul_nonneg hx hd.le,
      sq_le_sq₀ (by positivity : 0 ≤ ‖y‖ + δ) hn |>.mpr (by linarith)]

/-- Arbitrary phases are kept on every nonzero coefficient. The three
coordinate axes absorb the finite charge drift and the rounding error. -/
theorem grid (α : Labels) (hS : HasAxes S) {δ : ℝ} (hd : 0 < δ) (hc : cost α S < δ^2) :
    ∃ z : Mode S → ℂ, Admissible z ∧ ‖z - α ∘ embed S‖ < δ := by
  obtain ⟨q,hq,hl,hu⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds (pow_pos hd 2))).and
      ((fee_limit α S).eventually (gt_mem_nhds hc)))).exists
  let y := α ∘ embed S
  let μ := corrected hS y q
  let r : Mode S → ℝ := fun i => (μ.count i : ℝ)/q
  have hr (i : Mode S) : 0 ≤ r i := by unfold r; positivity
  refine ⟨fun i => Real.sqrt (r i) • phase (y i),⟨q,hq,μ,corrected_neutral hS y q,?_⟩,?_⟩
  · intro i
    rw [norm_smul,phase_unit,mul_one,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hr i)]
  · rw [pi_norm_lt_iff hd]
    intro i
    obtain ⟨hlo,hhi⟩ := correction_bounds hS y hq i
    exact phase_close hd (hr i) ((sub_lt_sub_left hl _).trans_le hlo)
      (hhi.trans_lt (add_lt_add_left hu _))

#print axioms grid
#print axioms Balanced.cost_zero

end ADM.Quantum.AntiWick.Infinite.Packet
