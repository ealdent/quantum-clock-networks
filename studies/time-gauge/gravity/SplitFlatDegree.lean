import SplitFlatDegreeEval
import SplitFlatDegreeWick

/-! # Finite homogeneous expansion of displaced Wick operators -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
variable {ι κ A : Type} {n k K : ℕ} {P : Block ι}

/-- The same bound holds for the total mass across all degrees. -/
theorem degree_mass_sum (h : P.On (fun l => l.length ≤ K)) (z : ι → ℝ)
    (hz : ∀ a, |z a| ≤ 1) :
    ∑ k ∈ range (K+1), Cost.mass (degree z k P) ≤ 2^K * Cost.mass P := by
  refine le_trans ?_ (affine_mass h z hz)
  have hh := affine_on h (fun _ _ hm hl => hm.length_le.trans hl) z 1
  simp only [degree,ofLength,Cost.mass,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  by_cases he : (affineBlock z 1 P).c i = 0
  · simp [he]
  rw [sum_ite_eq,if_pos (mem_range.mpr (Nat.lt_succ_of_le (hh i hi he)))]

variable [Ring A] [Algebra ℂ A]

theorem degree_wick {P : Chart n κ} (h : P.On (fun l => l.length ≤ K))
    (F : Family (Addr n κ) A) (z : Config n κ) (d : ℝ) :
    P.wick (Semi.displaced F z d) =
      ∑ k ∈ range (K+1), ((d:ℂ)^k) • (degree z k P).wick F := by
  let Q := Block.collect (range (K+1)) fun k => (degree z k P).scale (d^k)
  have he (x : Config n κ) : (affineBlock z d P).eval x = Q.eval x := by
    simp only [affine_eval,degree_eval h z d x,Q,Block.eval_collect,Block.eval_scale]
  rw [affine_wick,Repeat.wick_ext F he]
  simp only [Q,Block.wick_collect,Block.wick_scale,Complex.ofReal_pow]

/-- For a stationary background with zero symbol, only degrees two
and higher contribute to the full operator. -/
theorem degree_wick_tail {P : Chart n κ} (h : P.On (fun l => l.length ≤ K))
    (F : Family (Addr n κ) A) (z : Config n κ) (d : ℝ)
    (h₀ : P.eval z = 0) (h₁ : ∀ x, (Repeat.traced x P).eval z = 0) :
    P.wick (Semi.displaced F z d) =
      ∑ k ∈ Ico 2 (K+1), ((d:ℂ)^k) • (degree z k P).wick F := by
  rw [degree_wick h F z d]
  symm
  apply sum_subset (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
  intro i hi hni
  have he : i < 2 := lt_of_not_ge fun h₂ => hni (mem_Ico.mpr ⟨h₂,mem_range.mp hi⟩)
  interval_cases i
  · rw [degree_zero_wick,h₀,Complex.ofReal_zero,zero_smul,smul_zero]
  rw [degree_one_zero z P F h₁,smul_zero]

#print axioms degree_mass_sum
#print axioms degree_wick
#print axioms degree_wick_tail
end ADM.Split.FlatPair
