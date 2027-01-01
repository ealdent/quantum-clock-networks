import TorusOsgoodCosts

/-! # Exact derivative cost and disappearance of the high levels of a cylindrical symbol -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick (Fock basis)
open AntiWick.Infinite (analyze law plane density coeff mode)
open Bargmann (mono)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 650000
variable {κ : Type}

open AntiWick.Infinite (factorials)
variable [Fintype κ] [DecidableEq κ]

open AntiWick.Infinite (operator_inner analyze_basis mode_ae resolution_sq)

def cost (S : Finset κ) (high : Bool) (F : Symbol2 κ) (z : κ → ℂ) : ℝ :=
  (if high then firstCost Sᶜ F z else 0) + secondCost S F z / 2

theorem cost_mean (S : Finset κ) (high : Bool) (F : Symbol2 κ) (x : Fock κ) :
    meanOK x (cost S high F) ∧
    HasSum (fun r => (bands S).cost high r*‖F.env.level r x‖^2) (meanSq x (cost S high F)) := by
  have hf := (first_sq Sᶜ F x).1
  have hg := (second_sq S F x).1
  unfold meanOK at hf hg
  have hs := (second_sum S F x).mul_right (1/2)
  cases high
  · simp only [cost,Bands.cost,Bool.false_eq_true,if_false,zero_add,meanOK,meanSq,
      div_mul_eq_mul_div,integral_div]
    exact ⟨hg.div_const _,by simpa only [meanSq,div_eq_mul_inv,one_mul] using hs⟩
  · simp only [cost,Bands.cost,bands,if_true,meanOK,meanSq,add_mul,div_mul_eq_mul_div,
      integral_add hf (hg.div_const _),integral_div]
    exact ⟨hf.add (hg.div_const _),by
      simpa only [meanSq,div_eq_mul_inv,one_mul,bands] using (first_sum Sᶜ F x).add hs⟩

theorem cost_partial (S : Finset κ) (high : Bool) (F : Symbol2 κ) (x : Fock κ)
    (t : Finset (Row κ)) :
    ∑ r ∈ t, (bands S).cost high r*‖F.env.level r x‖^2 ≤ meanSq x (cost S high F) := by
  have h := (cost_mean S high F x).2
  exact (h.summable.sum_le_tsum t (fun r _ =>
    mul_nonneg ((bands S).cost_nonneg high r) (sq_nonneg _))).trans_eq h.tsum_eq

theorem real_budget (S : Finset κ) (high : Bool) (F : Symbol2 κ) {h b : ℝ}
    (hb : ∀ z, cost S high F z ≤ h*b^2) : Budget (bands S) high h b F.env.level :=
  fun x t => (cost_partial S high F x t).trans (meanSq_bound (cost_mean S high F x).1 hb)

def Cyl (S : Finset κ) (F : Symbol2 κ) := ∀ i ∉ S, ∀ z, (F.grad i).val z = 0

theorem Cyl.level {S : Finset κ} {F : Symbol2 κ} (hf : Cyl S F)
    (r : Row κ) (h : (bands S).high r ≠ 0) (x : Fock κ) : F.env.level r x = 0 := by
  obtain ⟨i,hi,hm⟩ : ∃ i ∉ S, i ∈ r.1 := by
    by_contra! hn
    apply h
    refine Finset.sum_eq_zero ?_
    intro i his
    exact Multiset.count_eq_zero_of_notMem (hn i (Finset.mem_compl.mp his))
  have hz : (F.grad i).mult x = 0 := by
    apply Lp.ext
    filter_upwards [(F.grad i).mult_ae x,Lp.coeFn_zero ℂ 2 (law κ)] with z he he'
    rw [he,he',hf i hi,zero_mul]
    rfl
  let s : Row κ := (r.1.erase i,r.2)
  have he : bump i s = r := Prod.ext (Multiset.cons_erase hm) rfl
  have ht := (F.one i s x).symm
  simp only [he,Envelope.level,hz,inner_zero_right] at ht
  exact (mul_eq_zero.mp ht).resolve_left (Complex.ofReal_ne_zero.mpr (step_pos i s.1).ne')

#print axioms real_budget
#print axioms Cyl.level
end ADM.Quantum.Osgood
