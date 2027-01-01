import LatticeAtlasEnvelope

/-! # Constructing all harmonics simultaneously, including their first two jets -/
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

theorem fixed_sine (i : Index) (r : ℝ) :
    Cost (fun _ : E => sine i.1.val r) (Real.exp (length i)) := by
  let a : Term E := ⟨0,i.1.val,r,1⟩
  have hv : a.value = fun _ => sine i.1.val r := by funext s; simp [a,Term.value]
  have hm : a.mass = Real.exp (length i) := by simp [a,Term.mass,Term.size,length]
  simpa only [hv,hm] using Fits.single (w := Term.mass) a

theorem wave_cost (l : E →L[ℝ] ℝ) (hl : ‖l‖ ≤ 1) (i : Index) (a r : ℝ) (ha : |a| ≤ 2*(K i)^2) :
    Cost (fun s => (envelope i * Real.sin (l s)) • a • sine i.1.val r) (budget i) := by
  have h := ((Cost.sine l).times (fixed_sine i r)).scale (envelope i * a)
  have e : (fun s => (envelope i * Real.sin (l s)) • a • sine i.1.val r) =
      (envelope i * a) • (fun s => Real.sin (l s) • sine i.1.val r) := by
    funext s
    rw [Pi.smul_apply,smul_smul,smul_smul,mul_right_comm]
  rw [e]
  refine h.mono ?_
  rw [abs_mul,abs_of_pos (envelope_pos i),budget,mul_comm (envelope i),
    mul_assoc,envelope,← Real.exp_add,← Real.exp_add]
  exact mul_le_mul ha (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)

def beam (L : Index → E →L[ℝ] ℝ) (i : Index) (s : E) : Tensor R :=
  (envelope i * Real.sin (L i s)) • atomTT i

theorem beam_budget (L : Index → E →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) :
    FamilyBudget (beam L) budget := by
  refine ⟨budget_sum,fun i _ => (atom_free i).scale _,?_,?_,?_⟩
  · intro i a b
    apply wave_cost _ (hL i)
    refine (pol_bound i a b).trans ?_
    nlinarith [TensorForm.K_ge_one i]
  · intro i j a b
    simp only [beam,Pi.smul_apply,atomTT,tensor,Derivation.map_smul,LatticeTT.d_sine,
      ← LatticeTT.phase_quarter]
    simp_rw [smul_smul (pol _ _ _ _)]
    apply wave_cost _ (hL i)
    rw [abs_mul]
    refine (mul_le_mul (pol_bound i a b) (component_bound i j)
      (abs_nonneg _) (by norm_num)).trans ?_
    nlinarith [TensorForm.K_ge_one i]
  · intro i j k a b
    simp only [beam,Pi.smul_apply,atomTT,tensor,Derivation.map_smul,LatticeTT.d_sine,
      LatticeTT.d_cosine]
    simp_rw [smul_smul (i.1.val j:ℝ),smul_smul (pol _ _ _ _)]
    apply wave_cost _ (hL i)
    rw [abs_mul,abs_mul,abs_neg,sq]
    exact mul_le_mul (pol_bound i a b)
      (mul_le_mul (component_bound i j) (component_bound i k) (abs_nonneg _)
        (TensorForm.K_pos i).le) (by positivity) (by norm_num)

#print axioms beam_budget
end ADM.Quantum.LatticeAtlas
