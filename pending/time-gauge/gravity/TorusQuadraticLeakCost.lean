import TorusQuadraticLeakBand

/-! # The first derivative cost grows at most linearly in the largest retained frequency -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Coord cutoff weakCoord weaken)
open TorusAtlas.Clip (Window domain)
open TorusQuantum (Mode)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode embed)
open AntiWick.Infinite.Packet (Labels)
open Noise
open scoped ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
variable {s c a t J l L : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site}

open LatticeAtlas (coefficient site)
open TensorForm (K)

/-- Both real Fourier coefficients contribute to the same band.
This is the stiffness estimate of TorusFluctSum, stated separately from the massive sum. -/
private theorem stiff_sum (x : Coord) (S : Finset Site) :
    bandTotal S (fun b => lapWeight b * bandSquare x b) ≤ 2 * stiffness (weakCoord x) := by
  let ev := (ContinuousLinearMap.apply ℝ ℝ (weakCoord x)).comp
    (ContinuousLinearMap.apply ℝ (Coord →L[ℝ] ℝ) (weakCoord x))
  have hs : Summable (fun j => gradientMode j (weakCoord x) * gradientMode j (weakCoord x)) :=
    (mass_sum gradientMode_norm).mapL ev
  simp only [gradientMode_eval, ← sq] at hs
  have h (k : Fin 2) :
      ∑ i ∈ S, siteFreq i ^ 2 * coefficient x.2 (idx i k) ^ 2 ≤ stiffness (weakCoord x) := by
    have hi : Function.Injective (fun i => idx i k) := fun _ _ e => congrArg site e
    simp only [siteFreq_eq _ k, ← mul_pow, stiffness_value]
    rw [← Finset.sum_image (f := fun j => (K j * coefficient x.2 j) ^ 2) hi.injOn]
    exact hs.sum_le_tsum _ (fun _ _ => sq_nonneg _)
  simp [bandTotal,lapWeight,bandSquare,bandRead,mul_add,Finset.sum_add_distrib,two_mul]
  exact add_le_add (h 0) (h 1)

theorem quadBand_sum (hl : 0 ≤ l) (d : ChartState) (S : Finset Site) :
    bandTotal S (quadBand l d) ≤ 2 * quad l (weaken d) := by
  have h := add_le_add (add_le_add (stiff_sum d.2.1 S)
    (mul_le_mul_of_nonneg_left (bandSq_sum d.2.1 S) hl))
    (mul_le_mul_of_nonneg_left (bandSq_sum d.2.2 S) (inertia_pos d.1).le)
  change _ ≤ 2 * (stiffness (weakCoord d.2.1) + l * physicalMass (weakCoord d.2.1) +
    inertia d.1 * physicalMass (weakCoord d.2.2))
  simp only [bandTotal,quadBand,add_mul,Finset.sum_add_distrib,← Finset.mul_sum] at h ⊢
  linarith only [h]

def leakFactor (s a : ℝ) (ρ : TorusQuantum.Width) (J : ℝ) :=
  (Pair.gradientFactor s ρ J + 1) * (8 * (2 + timeBudget s a))

theorem leakFactor_pos (s a : ℝ) (ρ : TorusQuantum.Width) (J : ℝ) :
    0 < leakFactor s a ρ J := by
  have h := Pair.gradientFactor_nonneg s ρ J
  have ht := timeBudget_pos s a
  unfold leakFactor
  positivity

private theorem gradient_bound {q k y : ℝ} (hy : 0 ≤ y) (hk : 0 < k) (hL : k ≤ L)
    (h : k * q ≤ β.hbar * Pair.gradientFactor s ρ J *
      (8 * (2 + timeBudget s a) * k^2 * y)) :
    q ≤ leakFactor s a ρ J * β.hbar * L * y := by
  have ht := timeBudget_pos s a
  have hp := β.hbar_pos
  apply le_of_mul_le_mul_left _ hk
  refine h.trans ?_
  calc
    _ ≤ β.hbar * (Pair.gradientFactor s ρ J + 1) *
        (8 * (2 + timeBudget s a) * k^2 * y) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hp.le) (by positivity)
    _ = k * (leakFactor s a ρ J * β.hbar * k * y) := by unfold leakFactor; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL (mul_nonneg (leakFactor_pos _ _ _ _).le hp.le)) hy) hk.le

variable {F : Probe (Mode S)}

theorem first_bound (hf : Realizes β ρ w S t (quad l) F) (hj : ClipBound a J)
    (hw : Pair.Matched s β) (hL : 1 ≤ L) (hs : ∀ i ∈ S, siteFreq i ≤ L)
    (hl : 0 ≤ l) (hu : l ≤ 1) (ht : |t| ≤ a) (z : Mode S → ℂ) :
    firstCost Finset.univ (hf.bdd.dilate β.positive.le).symbol z ≤
      (4 * leakFactor s a ρ J * β.hbar * L) * (F.dilate β.unit).value z := by
  let x := put (embed S) 0 z
  let d := slicePoint β ρ w S t (β.unit • x)
  have he : x ∘ embed S = z := put_comp _ _ _
  have hq : (F.dilate β.unit).value z = quad l (weaken d) := by
    rw [← he]
    exact hf.apply (β.unit • x)
  have hd : d ∈ domain s a := slice_inside w ht _
  have hk (i : Mode S) : bandFreq (band (embed S i)) ≤ L := by
    rcases i with g|⟨i,b⟩
    · exact hL
    · exact hs _ i.property
  have hi (i : Mode S) :
      ‖((hf.bdd.dilate β.positive.le).symbol.grad i).val z‖^2 ≤
        leakFactor s a ρ J * β.hbar * L * quadBand l d (band (embed S i)) := by
    have hg := Pair.matched_gradient hf ht (fun _ _ => (quad_smooth l).contDiffAt) hw hj x i
    rw [he] at hg
    refine gradient_bound (quadBand_nonneg hl _ _) (bandFreq_pos _) (hk i) (hg.trans ?_)
    exact mul_le_mul_of_nonneg_left (quad_weight hl hu hd _)
      (mul_nonneg β.hbar_pos.le (Pair.gradientFactor_nonneg _ _ _))
  have hsum := (tally (quadBand l d) (quadBand_nonneg hl d) S).trans
    (mul_le_mul_of_nonneg_left (quadBand_sum hl d S) zero_le_two)
  rw [firstCost,hq]
  refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum
    (mul_nonneg (mul_nonneg (leakFactor_pos s a ρ J).le β.hbar_pos.le)
      (zero_le_one.trans hL))).trans_eq ?_
  ring

#print axioms quadBand_sum
#print axioms first_bound
end ADM.Quantum.Osgood.Quadratic
