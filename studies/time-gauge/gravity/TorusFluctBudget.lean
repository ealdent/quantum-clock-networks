import TorusFluctSplit
import TorusFluctSum

/-! # No frequency or Planck loss in the summed commutator estimate -/
noncomputable section
namespace ADM.Quantum.Osgood.Noise
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed law vacuum)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Coord cutoff weaken)
open TorusAtlas.Clip (Window data data_mem domain compactSet mem_compactSet cutoff_mem rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
variable {s c a r t J B m : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}

def weight (S : Finset Site) (j : Mode S) := bandFreq (band (embed S j)) ^ 2

theorem weight_pos (S : Finset Site) (j : Mode S) : 0 < weight S j :=
  pow_pos (bandFreq_pos _) _

variable {F G : Probe (Mode S)}

theorem mode_cost (hf : Realizes β ρ w S t (remainder u t) F)
    (hg : Realizes β ρ w S t vacuumEnergy G) (ht : |t| ≤ a)
    (hw : ∀ i, β.width i = 1) (hj : ClipBound a J) (z : Labels) (i : Mode S) :
    weight S i * ‖((hf.bdd.dilate β.positive.le).symbol.grad i).val (z ∘ embed S)‖^2 +
      (1 / weight S i) * ‖((hg.bdd.dilate β.positive.le).symbol.grad i).val (z ∘ embed S)‖^2 ≤
      (β.hbar * (axisFactor ρ * J)^2) *
        expense u (slicePoint β ρ w S t (β.unit • z)) (band (embed S i)) := by
  let d := slicePoint β ρ w S t (β.unit • z)
  have hd : d ∈ domain s a := slice_inside w ht _
  have he : d.1 = s+t := rfl
  have h1 := hf.squared ht (smooth_remainder w _) hw hj z i
  rw [jet (w.inside _ hd),← he] at h1
  have h2 := hg.squared ht (smooth_energy _ _) hw hj z i
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 (weight_pos _ _).le)
    (mul_le_mul_of_nonneg_left h2 (one_div_nonneg.mpr (weight_pos _ _).le))).trans_eq ?_
  rw [expense,mul_add,mul_left_comm (weight S i),mul_left_comm (1 / weight S i)]
  rfl

def Within (u : Atlas s c) (a B : ℝ) :=
  ∀ d ∈ domain s a, ∀ R : Finset Site, bandTotal R (expense u d) ≤ B * vacuumEnergy (weaken d)

def budget (ρ : TorusQuantum.Width) (J B : ℝ) := (axisFactor ρ * J)^2 * 2 * B

theorem budget_nonneg (ρ : TorusQuantum.Width) (J : ℝ) (hB : 0 ≤ B) :
    0 ≤ budget ρ J B := by unfold budget; positivity

theorem total_cost (hf : Realizes β ρ w S t (remainder u t) F)
    (hg : Realizes β ρ w S t vacuumEnergy G) (ht : |t| ≤ a)
    (hw : ∀ i, β.width i = 1) (hj : ClipBound a J) (hb : Within u a B)
    (z : Mode S → ℂ) :
    (∑ i : Mode S, (weight S i * ‖((hf.bdd.dilate β.positive.le).symbol.grad i).val z‖^2 +
      (1 / weight S i) * ‖((hg.bdd.dilate β.positive.le).symbol.grad i).val z‖^2)) ≤
      β.hbar * (budget ρ J B * (G.dilate β.unit).value z) := by
  let x := put (embed S) 0 z
  let d := slicePoint β ρ w S t (β.unit • x)
  have he : x ∘ embed S = z := put_comp _ _ _
  have hq : (G.dilate β.unit).value z = vacuumEnergy (weaken d) := by
    rw [← he]
    exact hg.apply (β.unit • x)
  have h0 (b : Band) : 0 ≤ expense u d b := by unfold expense; positivity
  have h1 := (tally (expense u d) h0 S).trans (mul_le_mul_of_nonneg_left
    (hb _ (slice_inside w ht _) S) (by norm_num))
  rw [hq,← he]
  refine (Finset.sum_le_sum fun i _ => mode_cost hf hg ht hw hj x i).trans ?_
  rw [← Finset.mul_sum]
  have hp := β.hbar_pos
  refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ β.hbar * (axisFactor ρ * J)^2)).trans_eq ?_
  dsimp only [budget,d]
  ring

#print axioms weight_pos
#print axioms mode_cost
#print axioms budget_nonneg
#print axioms total_cost

end ADM.Quantum.Osgood.Noise
