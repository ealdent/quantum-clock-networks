import SplitFlatDegreeBase

/-! # Classical affine expansion and its first two homogeneous pieces -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
variable {ι κ A : Type} {n k K : ℕ} {P : Block ι}
open Repeat (traced line at_line)

private theorem prefix_eval (a : ι) (P : Block ι) (x : ι → ℝ) :
    (prefixBlock a P).eval x = x a * P.eval x := by
  simp only [prefixBlock,Block.eval,mono_cons,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem word_eval (z : ι → ℝ) (d : ℝ) (l : List ι) (x : ι → ℝ) :
    (affineWord z d l).eval x = mono (fun a => z a + d * x a) l := by
  induction l with
  | nil => simp [affineWord,mono]
  | cons a l ih =>
    rw [affineWord,Block.eval_plus,Block.eval_scale,Block.eval_scale,prefix_eval,ih,mono_cons]
    ring

theorem affine_eval (z : ι → ℝ) (d : ℝ) (P : Block ι) (x : ι → ℝ) :
    (affineBlock z d P).eval x = P.eval (fun a => z a + d * x a) := by
  simp only [affineBlock,Block.eval_collect,Block.eval_scale,word_eval]
  rfl

private theorem mono_scaling (t : ℝ) (x : ι → ℝ) (l : List ι) :
    mono (fun a => t * x a) l = t ^ l.length * mono x l := by
  induction l with
  | nil => simp [mono]
  | cons a l ih => rw [mono_cons,mono_cons,ih,List.length_cons,pow_succ']; ring

private theorem sum_by_length (h : P.On (fun l => l.length ≤ K)) (t : ℝ) (x : ι → ℝ) :
    P.eval (fun a => t * x a) = ∑ k ∈ range (K+1), t^k * (ofLength k P).eval x := by
  simp only [ofLength,Block.eval,mono_scaling,Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i hi => ?_
  by_cases hc : P.c i = 0
  · simp [hc]
  rw [Finset.sum_ite_eq,if_pos (mem_range.mpr (Nat.lt_succ_of_le (h i hi hc)))]
  exact mul_left_comm _ _ _

theorem degree_eval (h : P.On (fun l => l.length ≤ K)) (z : ι → ℝ) (t : ℝ) (x : ι → ℝ) :
    P.eval (fun a => z a + t * x a) = ∑ k ∈ range (K+1), t^k * (degree z k P).eval x := by
  have e := affine_on h (fun _ _ hm hl => hm.length_le.trans hl) z 1
  simpa only [degree,affine_eval,one_mul] using sum_by_length e t x

private theorem zeroth (P : Block ι) (x : ι → ℝ) : (ofLength 0 P).eval x = P.eval 0 := by
  simp only [ofLength,Block.eval,Finset.sum_filter]
  apply sum_congr rfl
  intro i _
  cases P.w i <;> simp [mono]

private theorem first (P : Block ι) (x : ι → ℝ) :
    (ofLength 1 P).eval x = (traced x P).eval 0 := by
  simp only [traced,Block.eval_collect,Block.eval_scale,eval_per,Block.eval_atom]
  change (ofLength 1 P).eval x = ∑ i ∈ P.terms, P.c i * tangent 0 x (P.w i)
  simp only [ofLength,Block.eval,Finset.sum_filter]
  apply sum_congr rfl
  intro i _
  cases P.w i with
  | nil => simp [tangent]
  | cons a l => cases l <;> simp [tangent_cons,mono]

theorem degree_zero_eval (z : ι → ℝ) (P : Block ι) (x : ι → ℝ) :
    (degree z 0 P).eval x = P.eval z := by
  simp only [degree,zeroth,affine_eval,Pi.zero_apply,mul_zero,add_zero]

theorem degree_one_eval (z : ι → ℝ) (P : Block ι) (x : ι → ℝ) :
    (degree z 1 P).eval x = (traced x P).eval z := by
  rw [degree,first]
  have ha := at_line 0 x (affineBlock z 1 P) 0
  have hb := at_line z x P 0
  have he (u : ι → ℝ) : line u x 0 = u := by funext a; simp [line]
  simp only [he,affine_eval,line,Pi.zero_apply,zero_add,one_mul] at ha hb
  exact ha.unique hb

variable [Ring A] [Algebra ℂ A]

theorem degree_zero_wick (z : ι → ℝ) (P : Block ι) (F : Family ι A) :
    (degree z 0 P).wick F = (P.eval z:ℂ) • (1:A) := by
  rw [←Family.W_nil F,←Block.wick_atom]
  exact Repeat.wick_ext F fun x => by simp [degree_zero_eval,mono]

theorem degree_one_zero (z : ι → ℝ) (P : Block ι) (F : Family ι A)
    (h : ∀ x, (traced x P).eval z = 0) : (degree z 1 P).wick F = 0 :=
  Repeat.wick_zero F fun x => (degree_one_eval z P x).trans (h x)

#print axioms affine_eval
#print axioms degree_eval
#print axioms degree_zero_eval
#print axioms degree_one_eval
#print axioms degree_zero_wick
#print axioms degree_one_zero
end ADM.Split.FlatPair
