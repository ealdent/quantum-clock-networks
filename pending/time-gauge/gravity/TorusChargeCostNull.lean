import TorusChargeCostStress

/-! # Null outer product selected by minimal escaping cost -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Cost
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

open Charge
variable {α β : Labels} {ψ : ℝ → ↥neutral}


/-- Index none is the time component. We employ positive massless energy |k|. -/
def light (v : I → ℝ) : Option I → ℝ
  | none => size v
  | some i => v i

theorem null (v : I → ℝ) :
    -(light v none)^2 + ∑ j : I, (light v (some j))^2 = 0 := by
  simp [light,size_sq]

def block (v : I → ℝ) (a b : Option I) := light v a * light v b / size v

@[simp] theorem block_time (v : I → ℝ) (a : Option I) : block v none a = light v a := by
  by_cases h : size v = 0
  · rw [size_eq_zero.mp h]
    cases a <;> simp [block,light,size]
  exact mul_div_cancel_left₀ _ h

@[simp] theorem block_time' (v : I → ℝ) (a : Option I) : block v a none = light v a := by
  rw [block,mul_comm]
  exact block_time v a

theorem size_neg (v : I → ℝ) : size (-v) = size v := by simp [size]

def stress4 (x : Sample) (a b : Option I) : ℝ := tail (fun i => block (vectorAt i) a b) x

theorem stress4_time (x : Sample) : stress4 x none none = energy x := by
  unfold stress4 energy
  have he (a : AllMode) : light (vectorAt a) none = freq a := size_component a
  simp only [block_time,he]

/-- An angular aperture δ excludes directions u satisfying 1 + d·u < δ,
where d points along the observed net charge. -/
def offWeight (α : Labels) (δ : ℝ) (a : AllMode) :=
  if δ * freq a ≤ tilt (direction (flow α)) a then freq a else 0

theorem off_limit (hp : Localized α ψ) (ha : HasFirst α)
    (hc : Tendsto (budget freq) (occupationLaw ψ) (𝓝 (minimum α)))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (tail (offWeight α δ)) (escaping ψ) (𝓝 0) := by
  have hn := (law_limit ψ).eventually (positive ψ)
  refine squeeze_zero' ?_ ?_ (show Tendsto
    (fun x => tail (tilt (direction (flow α))) x / δ) (escaping ψ) (𝓝 0) by
      simpa only [sub_self,zero_div] using (gap_limit hp ha hc).div_const δ)
  · filter_upwards [hn] with x hx
    refine Finset.sum_nonneg fun a _ => mul_nonneg (mul_nonneg hx.le (Nat.cast_nonneg _)) ?_
    unfold offWeight
    split
    · exact freq_nonneg _
    exact le_rfl
  filter_upwards [hn] with x hx
  rw [le_div_iff₀ hδ,tail,tail,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  rw [mul_assoc,mul_comm _ δ]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hx.le (Nat.cast_nonneg _))
  unfold offWeight
  split
  · assumption
  rw [mul_zero]
  exact tilt_nonneg (direction_le _) _

/-- At the threshold the entire 4 × 4 tail stress tends to the massless
outer product for spatial momentum -Q. The zero-charge case gives zero. -/
theorem null_limit (hp : Localized α ψ) (ha : HasFirst α)
    (hc : Tendsto (budget freq) (occupationLaw ψ) (𝓝 (minimum α))) :
    Tendsto stress4 (escaping ψ) (𝓝 (block (-flow α))) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  cases i <;> cases j
  · simp only [stress4_time,block_time,light,size_neg]
    exact energy_optimal hp ha hc
  · rename_i j
    simp only [stress4,block_time,light]
    exact flux_limit hp ha j
  · rename_i i
    simp only [stress4,block_time',light]
    exact flux_limit hp ha i
  · rename_i i j
    have ht : block (-flow α) (some i) (some j) = tensor (flow α) i j := by
      simp [block,light,tensor,size_neg]
    rw [ht]
    exact stress_optimal hp ha hc i j

#print axioms null
#print axioms off_limit
#print axioms null_limit

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
