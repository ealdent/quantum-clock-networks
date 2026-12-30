import TorusGravitonEnergyGradient

/-! # Reciprocal frequency weights for the matched commutator -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open LatticeCharge (Site)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas weaken)
open TorusAtlas.Clip (Window domain rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
open Noise
variable {s c a t J D : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}
  {F G : Probe (Mode S)}

open TorusAtlas (weakCoord)

private theorem remainder_weight (L : Differential) (b : Band) :
    weightedSquare L b ≤ bandFreq b ^ 2 * magBand L b ^ 2 := by
  unfold weightedSquare magBand
  have h := le_mul_of_one_le_left (sq_nonneg (posBand L b)) (one_le_pow₀ (bandFreq_one b) (n:=2))
  linarith only [h,mul_nonneg (sq_nonneg (bandFreq b))
    (mul_nonneg (posBand_nonneg L b) (momBand_nonneg L b))]

private theorem meter_weight (d : ChartState) (b : Band) :
    (1 / bandFreq b ^ 2) * weightedSquare (vacuumJet d) b ≤
      (1 / bandFreq b ^ 2) * magBand (vacuumJet d) b ^ 2 +
        8 * inertia d.1 ^ 2 * bandSquare d.2.2 b := by
  have hm : momBand (vacuumJet d) b ^ 2 ≤ 8 * inertia d.1 ^ 2 * bandSquare d.2.2 b := by
    simp only [momBand,vacuum_momentum]
    refine add_sq_le.trans_eq ?_
    rw [sq_abs,sq_abs,bandSquare]
    ring
  have hk := bandFreq_pos b
  rw [weightedSquare,mul_add,← mul_assoc _ (bandFreq b ^ 2),one_div,inv_mul_cancel₀
    (pow_ne_zero 2 hk.ne'),one_mul,← one_div]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (posBand_nonneg _ _)
    (le_add_of_nonneg_right (momBand_nonneg _ _)) _) (by positivity)) hm

/-- The only extra cost relative to the unit-width estimate is the
unweighted momentum square of the energy differential. -/
def matchedExpense (u : Atlas s c) (d : ChartState) (b : Band) :=
  expense u d b + 8 * inertia d.1 ^ 2 * bandSquare d.2.2 b

theorem expense_sum (hb : Within u a D) {d : ChartState} (hd : d ∈ domain s a)
    (R : Finset Site) :
    bandTotal R (matchedExpense u d) ≤ (D + 16 * timeBudget s a) * vacuumEnergy (weaken d) := by
  have he : bandTotal R (matchedExpense u d) = bandTotal R (expense u d) +
      8 * inertia d.1 ^ 2 * bandTotal R (bandSquare d.2.2) := by
    simp only [bandTotal,matchedExpense,Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  rw [he,add_mul]
  refine add_le_add (hb _ hd _) ?_
  calc
    _ ≤ 8 * inertia d.1 ^ 2 * (2 * physicalMass (weakCoord d.2.2)) :=
      mul_le_mul_of_nonneg_left (bandSq_sum _ _) (by positivity)
    _ = 16 * inertia d.1 * (inertia d.1 * physicalMass (weakCoord d.2.2)) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (inertia_bounds hd).1 (by norm_num))
      (le_add_of_nonneg_left (add_nonneg (physicalMass_pos _) (stiffness_pos _)))
      (mul_nonneg (inertia_pos _).le (physicalMass_pos _))
      (mul_nonneg (by norm_num) (timeBudget_pos _ _).le)

def freq (S : Finset Site) (i : Mode S) := bandFreq (band (embed S i))

theorem freq_pos (S : Finset Site) (i : Mode S) : 0 < freq S i := bandFreq_pos _

private theorem reciprocal {k x C y : ℝ} (hk : 0 < k) (h : k * x ≤ C * y) :
    (1 / k) * x ≤ C * ((1 / k^2) * y) := by
  calc
    _ = (1 / k^2) * (k * x) := by field_simp
    _ ≤ (1 / k^2) * (C * y) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

private theorem matched_mode (hf : Realizes β ρ w S t (remainder u t) F)
    (hg : Realizes β ρ w S t vacuumEnergy G) (ht : |t| ≤ a)
    (hw : Matched s β) (hj : ClipBound a J) (z : Labels) (i : Mode S) :
    freq S i * ‖((hf.bdd.dilate β.positive.le).symbol.grad i).val (z ∘ embed S)‖^2 +
      (1 / freq S i) * ‖((hg.bdd.dilate β.positive.le).symbol.grad i).val (z ∘ embed S)‖^2 ≤
      (β.hbar * gradientFactor s ρ J) *
        matchedExpense u (slicePoint β ρ w S t (β.unit • z)) (band (embed S i)) := by
  let d := slicePoint β ρ w S t (β.unit • z)
  have hd : d ∈ domain s a := slice_inside w ht _
  have he : d.1 = s+t := rfl
  have h₁ := matched_gradient hf ht (smooth_remainder w _) hw hj z i
  rw [jet (w.inside _ hd),← he] at h₁
  have h₂ := matched_gradient hg ht (smooth_energy _ _) hw hj z i
  refine (add_le_add h₁ (reciprocal (bandFreq_pos _) h₂)).trans ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg β.hbar_pos.le (gradientFactor_nonneg _ _ _))
  rw [matchedExpense,expense,add_assoc]
  exact add_le_add (remainder_weight _ _) (meter_weight d _)

def matchedBudget (s a : ℝ) (ρ : TorusQuantum.Width) (J D : ℝ) :=
  gradientFactor s ρ J * 2 * (D + 16 * timeBudget s a)

theorem matched_total (hf : Realizes β ρ w S t (remainder u t) F)
    (hg : Realizes β ρ w S t vacuumEnergy G) (ht : |t| ≤ a)
    (hw : Matched s β) (hj : ClipBound a J) (hb : Within u a D)
    (z : Mode S → ℂ) :
    (∑ i : Mode S, (freq S i * ‖((hf.bdd.dilate β.positive.le).symbol.grad i).val z‖^2 +
      (1 / freq S i) * ‖((hg.bdd.dilate β.positive.le).symbol.grad i).val z‖^2)) ≤
      β.hbar * (matchedBudget s a ρ J D * (G.dilate β.unit).value z) := by
  let x := put (embed S) 0 z
  let d := slicePoint β ρ w S t (β.unit • x)
  have he : x ∘ embed S = z := put_comp _ _ _
  have hq : (G.dilate β.unit).value z = vacuumEnergy (weaken d) := by
    rw [← he]
    exact hg.apply (β.unit • x)
  have h₀ (b : Band) : 0 ≤ matchedExpense u d b :=
    add_nonneg (by unfold expense; positivity) (mul_nonneg (by positivity) (bandSquare_pos _ _))
  have h₁ := (tally (matchedExpense u d) h₀ S).trans (mul_le_mul_of_nonneg_left
    (expense_sum hb (slice_inside w ht _) S) (by norm_num))
  rw [hq,← he]
  refine (Finset.sum_le_sum fun i _ => matched_mode hf hg ht hw hj x i).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left h₁
    (mul_nonneg β.hbar_pos.le (gradientFactor_nonneg s ρ J))).trans_eq ?_
  dsimp only [matchedBudget,d]
  ring

#print axioms expense_sum
#print axioms freq_pos
#print axioms matched_total

end ADM.Quantum.Osgood.Pair
