import LatticeAtlasSums
import DeSitterPhysicalIndex

/-! # An explicit common exponential envelope on the three-dimensional lattice

The cost of the fixed Fourier algebra is exp(|p|₁). The extra exp(−|p|₂)
pays for the two curvature derivatives and the multiplicity of lattice sites. -/
noncomputable section
namespace ADM.Quantum.LatticeAtlas
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open LatticeChart
open scoped ContDiff
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open TensorForm (Index K vector amplitude)
open LatticeTT (pol)

open HJ.Flow.DeSitter.Torus (indices indices_freq)

def length (i : Index) := ∑ j, |(i.1.val j : ℝ)|
def envelope (i : Index) := Real.exp (-(length i + K i))
def budget (i : Index) := 2 * (K i)^2 * Real.exp (1 - K i)

theorem envelope_pos (i : Index) : 0 < envelope i := Real.exp_pos _

theorem budget_sum : Summable budget := by
  have h : Summable (fun i : Index => 1 / (K i)^4) := by
    have t := indices.summable_iff.mpr HJ.Flow.DeSitter.fourth_sum
    simpa only [Function.comp_def,indices_freq] using t
  refine Summable.of_nonneg_of_le (fun i => by unfold budget; positivity) ?_
    (h.mul_left (2 * (Nat.factorial 6 : ℝ) * Real.exp 1))
  intro i
  have hk := TensorForm.K_pos i
  have he : (K i)^6 ≤ (Nat.factorial 6:ℝ) * Real.exp (K i) :=
    (div_le_iff₀' (by positivity)).mp (Real.pow_div_factorial_le_exp (K i) hk.le 6)
  unfold budget
  rw [Real.exp_sub,← mul_div_assoc,← mul_div_assoc,mul_one,div_le_div_iff₀
    (Real.exp_pos _) (pow_pos hk 4)]
  convert mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * Real.exp 1 by positivity) using 1 <;> ring

theorem component_bound (i : Index) (a : I) : |(i.1.val a:ℝ)| ≤ K i := by
  apply le_of_sq_le_sq _ (TensorForm.K_pos i).le
  rw [sq_abs,K,LatticeTT.freq_sq]
  exact Finset.single_le_sum (f := fun j => (i.1.val j:ℝ)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ _)

theorem pol_bound (i : Index) (a b : I) : |pol i.1.val i.2.1 a b| ≤ 2 := by
  let A := pol i.1.val i.2.1
  have h : (A a b)^2 ≤ pair A A := by
    simp only [pair,sq]
    refine le_trans (Finset.single_le_sum (f := fun j => A a j * A a j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ b)) ?_
    exact Finset.single_le_sum (f:=fun i => ∑ j, A i j * A i j)
      (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ a)
  rw [show pair A A = 2 from LatticeTT.pol_norm (TensorForm.forward_ne i.1.property) _] at h
  change |A a b| ≤ 2
  rw [abs_le]
  constructor <;> nlinarith

def atomTT (i : Index) := tensor i.1.val (pol i.1.val i.2.1) (TensorForm.shift i.2.2)

theorem atom_free (i : Index) : Free (atomTT i) := by
  have h := LatticeTT.pol_tt (TensorForm.forward_ne i.1.property) i.2.1
  exact ⟨LatticeTT.tensor_sym _ h.1 _,LatticeTT.tensor_trace h _,LatticeTT.tensor_div h _⟩

theorem atom_pack (i : Index) : packT (atomTT i) = vector i := rfl

#print axioms budget_sum
#print axioms atom_free
end ADM.Quantum.LatticeAtlas
