import SplitFlatResponse
import SplitEnergyNumber

/-! # A lower bound immune to scalar energy subtraction -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

/-- The fluctuation scale for one uniform lapse on a flat background. -/
def cost (n : ℕ) (d : ℝ) := d^2 * Real.sqrt (count n) * ((n+1:ℕ):ℝ)^2

def prefactor : ℝ := 3 / (128 * Real.pi ^ 2)

theorem prefactor_pos : 0 < prefactor := by unfold prefactor; positivity
theorem cost_nonneg (n : ℕ) (d : ℝ) : 0 ≤ cost n d := by unfold cost; positivity

theorem response_scale (n : ℕ) (d : ℝ) :
    3 * d^2 * count n / (32 * mesh n ^ 2) =
      Real.sqrt (count n) * (prefactor * cost n d) := by
  have hs := Real.sq_sqrt (count_pos n).le
  unfold cost prefactor mesh
  field_simp
  ring_nf
  rw [hs]

theorem vacuum_packet (hn : 20 ≤ n) (x : Cell n) : Grid.gram (packet x) 1 = 0 := by
  have h := packet_read x 1
  rw [Module.End.one_apply,mul_one,test_two,if_neg (different hn x)] at h
  exact h

theorem lower_for (hn : 20 ≤ n) (d : ℝ) (v : Repeat.State)
    (hv : ∀ x : Cell n, Grid.gram (packet x) v = 0) :
    prefactor * cost n d ≤ ‖Finite.embed (displacedNormal n d 1 - v)‖ := by
  have h := packet_bound hn (displacedNormal n d 1 - v)
    (Real.sqrt (count n) * (prefactor * cost n d)) (fun x => by
      rw [Energy.gram_sub,hv,sub_zero,response_packet hn,response_scale])
  rw [mul_pow,Real.sq_sqrt (count_pos n).le] at h
  exact le_of_sq_le_sq (le_of_mul_le_mul_left h (count_pos n)) (norm_nonneg _)

theorem lower_scalar (hn : 20 ≤ n) (d : ℝ) (c : ℂ) :
    prefactor * cost n d ≤ ‖Finite.embed (displacedNormal n d 1 - c • (1:Repeat.State))‖ :=
  lower_for hn d _ (fun x => by rw [Grid.gram_smul_right,vacuum_packet hn,mul_zero])

theorem lower (hn : 20 ≤ n) (d : ℝ) :
    prefactor * cost n d ≤ ‖Finite.embed (displacedNormal n d 1)‖ := by
  simpa only [zero_smul,sub_zero] using lower_scalar hn d 0

theorem density_le (n : ℕ) (d : ℝ) : d^2 * count n ≤ cost n d := by
  have hk : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left 1 n
  have hs : Real.sqrt (count n) ≤ ((n+1:ℕ):ℝ)^2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [count,←pow_mul]
    exact pow_le_pow_right₀ hk (by decide)
  calc
    _ = d^2 * Real.sqrt (count n) * Real.sqrt (count n) := by
      rw [mul_assoc,Real.mul_self_sqrt (count_pos n).le]
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

#print axioms prefactor_pos
#print axioms cost_nonneg
#print axioms response_scale
#print axioms vacuum_packet
#print axioms lower_for
#print axioms lower_scalar
#print axioms lower
#print axioms density_le

end ADM.Split.FlatPair
