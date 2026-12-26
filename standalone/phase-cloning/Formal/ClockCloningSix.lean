import Formal.ClockCloningInterval

/-!
Rational brackets for the success price at six ticks. First bracket
a parameter giving exactly 99 percent first-output fidelity. The
ratio estimate uses opposite endpoints in its two positive sums.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

def low : ℝ := 329508907/10000000
def high : ℝ := 3295089071/100000000

theorem low_pos : 0 ≤ low := by norm_num [low]
theorem ordered : low ≤ high := by norm_num [low,high]

theorem local_six (b : ℝ) : accuracy 6 b =
    (∑ q : ZMod 6, reciprocal b (Witness.capacity q)^2) /
    (∑ q : ZMod 6, (Witness.capacity q)⁻¹ * reciprocal b (Witness.capacity q)^2) :=
  agreement_formula b

set_option maxHeartbeats 1800000 in
theorem bracket : accuracy 6 low ≤ 99/100 ∧ 99/100 ≤ accuracy 6 high := by
  rw [local_six,local_six,six_sum (fun x => reciprocal low x ^ 2),
    six_sum (fun x => x⁻¹ * reciprocal low x ^ 2),six_sum (fun x => reciprocal high x ^ 2),
    six_sum (fun x => x⁻¹ * reciprocal high x ^ 2)]
  norm_num [low,high,reciprocal]

theorem crosses :
    ∃ a : ℝ, a ∈ Set.Icc low high ∧ accuracy 6 a = 99/100 :=
  intermediate_value_Icc ordered ((continuous_accuracy (d:=6)).mono
    (fun _ h => low_pos.trans h.1)) (show 99/100 ∈ Set.Icc _ _ from bracket)

def widthAt (i : ℕ) : ℝ := (max i (6-i):ℕ)
def termAt (b : ℝ) (i : ℕ) := (reciprocal b (widthAt i / 6) / widthAt i)^2

theorem six_volume (b : ℝ) :
    volume 6 b = ∑ i ∈ range 6, widthAt i * termAt b i := by
  rw [← index_sum (d:=6) (fun i => widthAt i * termAt b i)]
  simp only [volume,perEntry,Witness.price,excess,Witness.capacity,Witness.count,
    widthAt,termAt,reciprocal,Nat.cast_ofNat]

theorem six_peak (b : ℝ) :
    peak 6 b = ∑ i ∈ range 6, (if i = 6-i then (1:ℝ) else 2) * termAt b i := by
  rw [← index_sum (d:=6) (fun i => (if i = 6-i then (1:ℝ) else 2) * termAt b i)]
  simp only [peak,copies,perEntry,Witness.price,excess,Witness.capacity,Witness.count,
    widthAt,termAt,reciprocal,Nat.cast_ofNat]

set_option maxHeartbeats 2400000 in
theorem rational :
    9881923858/10000000000 ≤ 2 * volume 6 high / peak 6 low / 6 ∧
    2 * volume 6 low / peak 6 high / 6 ≤ 9881923859/10000000000 := by
  rw [six_volume,six_volume,six_peak,six_peak]
  norm_num [sum_range_succ,low,high,widthAt,termAt,reciprocal]

theorem six : ∃ a : ℝ, 0 ≤ a ∧ accuracy 6 a = 99/100 ∧
    9881923858/10000000000 ≤ success 6 a ∧ success 6 a ≤ 9881923859/10000000000 := by
  obtain ⟨t,g,k⟩ := crosses
  obtain ⟨u,v⟩ := interval (d:=6) low_pos g.1 g.2
  rw [Nat.cast_ofNat] at u v
  exact ⟨t,low_pos.trans g.1,k,rational.1.trans u,v.trans rational.2⟩

theorem six_unrestricted : success 6 0 = 9/11 := by
  rw [success,six_volume,six_peak]
  norm_num [sum_range_succ,widthAt,termAt,reciprocal]

end ClockNetwork.Cloning
