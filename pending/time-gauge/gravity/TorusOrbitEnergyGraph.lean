import TorusOrbitEnergySum

/-! # Finite section estimates with constants uniform in both cutoffs -/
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

private theorem pair_abs (x y C : ℝ) :
    (|C*x| + |C*y|)^2 ≤ 2*C^2*(x^2+y^2) := by
  nlinarith only [sq_abs (C*x),sq_abs (C*y),sq_nonneg (|C*x|-|C*y|)]

def lowPrice (c s a : ℝ) := 8 + 2 * speedFactor c (s-a)^2

theorem lowPrice_nonneg (c s a : ℝ) : 0 ≤ lowPrice c s a := by unfold lowPrice; positivity

theorem oscillator_cost (c : ℝ) (hd : d ∈ domain s a) (b : Band) :
    posBand (massJet d) b ^ 2 + momBand (oscillatorJet c d) b ^ 2 ≤
      lowPrice c s a * pairSquare d b := by
  simp only [posBand,momBand,massJet_position,oscillator_momentum]
  refine le_trans (add_le_add (pair_abs _ _ _) (pair_abs _ _ _)) ?_
  have h := pow_le_pow_left₀ (abs_nonneg _) (speedFactor_bound c hd) 2
  rw [sq_abs,sq_abs] at h
  unfold pairSquare lowPrice
  rw [mul_add (8+2*speedFactor c (s-a)^2)]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (by nlinarith : (2:ℝ)*2^2 ≤ 8 + 2 * speedFactor c (s-a)^2) (bandSquare_pos d.2.1 b))
    (mul_le_mul_of_nonneg_right (by linarith only [h] : 2*speedFactor c d.1 ^ 2 ≤ 8 + 2*speedFactor c (s-a)^2) (bandSquare_pos d.2.2 b))

def highPrice (B s a : ℝ) := 4 * (8+4*timeBudget s a) * B

theorem highPrice_nonneg (hB : 0 ≤ B) (s a : ℝ) : 0 ≤ highPrice B s a := by
  have h := timeBudget_pos s a
  unfold highPrice
  positivity

theorem remainder_cost (h : RateRemainder u a B) (hd : d ∈ domain s a) (b : Band) :
    4 * (magBand (vacuumJet d) b * magBand (vacuumRemainder u d) b) ≤
      highPrice B s a * (sizeTT d ^ 2 * (1/bandFreq b ^ 4)) := by
  have hb := bandFreq_pos b
  have ht := timeBudget_pos s a
  have hp := sizeTT_nonneg d
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (vacuum_jet_growth hd b)
    (h d hd b) (magBand_nonneg _ _) (by positivity)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  unfold highPrice
  field_simp


def totalPrice (c s a B : ℝ) := lowPrice c s a + highPrice B s a

theorem totalPrice_nonneg (hB : 0 ≤ B) (c s a : ℝ) : 0 ≤ totalPrice c s a B :=
  add_nonneg (lowPrice_nonneg c s a) (highPrice_nonneg hB s a)

theorem point_cost (hc : c ≠ 0) (hB : 0 ≤ B) (h : RateRemainder u a B)
    (hd : d ∈ domain s a) (b : Band) (z : ChartState) :
    graphCost a (inverseClock c d.1) d z (vacuumJet d) (clockJet u d) 0 (oscillatorJet c d) b ≤
      totalPrice c s a B * (pairSquare d b + sizeTT d ^ 2 * (1 / bandFreq b ^ 4)) := by
  have he : magBand 0 b = 0 := by simp [magBand,momBand,posBand]
  rw [graphCost,oscillator_split hc,show clockJet u d - 0 = clockJet u d by apply ContinuousLinearMap.ext; intro v; exact sub_zero (clockJet u d v),he,mul_zero,zero_mul,mul_zero,add_zero]
  have hp := bandFreq_pos b
  refine le_trans (add_le_add (oscillator_cost c hd b) (remainder_cost h hd b)) ?_
  rw [totalPrice,mul_add (lowPrice _ _ _ + _)]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (highPrice_nonneg hB s a)) (pairSquare_pos d b))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (lowPrice_nonneg c s a)) (by positivity))

def finitePrice (c s a B : ℝ) :=
  totalPrice c s a B * (2 + (5 + ∑' i, summand i)) * timeBudget s a

theorem sumFactor_nonneg : 0 ≤ 2 + (5 + ∑' i, summand i) := by
  have : 0 ≤ ∑' i, summand i := tsum_nonneg fun i => (summand_pos i).le
  positivity

theorem finitePrice_nonneg (hB : 0 ≤ B) (c s a : ℝ) : 0 ≤ finitePrice c s a B :=
  mul_nonneg (mul_nonneg (totalPrice_nonneg hB c s a) sumFactor_nonneg) (timeBudget_pos _ _).le

theorem vacuum_section_cost (hc : c ≠ 0) (hB : 0 ≤ B) (h : RateRemainder u a B)
    (hd : d ∈ domain s a) (z : ChartState) (R : Finset Site) :
    bandTotal R (graphCost a (inverseClock c d.1) d z (vacuumJet d) (clockJet u d) 0
      (oscillatorJet c d)) ≤ finitePrice c s a B * vacuumEnergy (weaken d) := by
  have hp := totalPrice_nonneg hB c s a
  have hr := sum_bandFreq R
  have hz := mul_le_mul_of_nonneg_left hr (sq_nonneg (sizeTT d))
  have h₁ := bandTotal_le (h:=fun b => 1 / bandFreq b ^ 4) (g:=pairSquare d)
    (E:=sizeTT d ^ 2) R (fun b => point_cost hc hB h hd b z)
  refine (h₁.trans (mul_le_mul_of_nonneg_left (add_le_add (pairSq_sum d R) hz) hp)).trans ?_
  rw [finitePrice, mul_assoc _ (timeBudget s a),sizeTT_sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (comoving_bound hd) (mul_nonneg hp sumFactor_nonneg))
  exact le_of_eq (by ring)

#print axioms oscillator_cost
#print axioms remainder_cost
#print axioms vacuum_section_cost
end ADM.Quantum.Osgood
