import SplitAllCellWord

/-! # Paying for the inverse-side error with the gain at a short or isolated word -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick SplitADM Cost
open Wave.Cube (Frequency side)
open Grid (gram)
open Cloud (S t Word ordered)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

attribute [local irreducible] kinetic potential

variable {k j : ℕ}

def factor (j : ℕ) (b : Bool) (l : Word j Slot) : ℝ :=
  if b = false ∧ l.length = 10 then 1 else (side j:ℝ)

def allowance (j : ℕ) (b : Bool) (l : Word j Slot) : ℝ :=
  factor j b l * freeWeight j b l

theorem factor_ge (j : ℕ) (b : Bool) (l : Word j Slot) : 1 ≤ factor j b l := by
  unfold factor
  split
  · exact le_rfl
  exact_mod_cast (show 1 ≤ side j by unfold side; omega)

theorem allowance_nonneg (j : ℕ) (b : Bool) (l : Word j Slot) : 0 ≤ allowance j b l :=
  mul_nonneg (zero_le_one.trans (factor_ge _ _ _)) (freeWeight_nonneg _ _ _)

private theorem factor_gain (b : Fin k → Bool) (l : Fin k → Word j Slot)
    (he : ¬ ∀ i, b i = false ∧ (l i).length = 10) :
    (side j:ℝ) ≤ ∏ i, factor j (b i) (l i) := by
  obtain ⟨m,hm⟩ := not_forall.mp he
  let f := fun i => factor j (b i) (l i)
  have h : 1 ≤ ∏ i ∈ Finset.univ.erase m, f i := by
    calc
      (1:ℝ) = ∏ _ ∈ Finset.univ.erase m, (1:ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) (fun i _ => factor_ge _ _ _)
  have hf : f m = (side j:ℝ) := if_neg hm
  calc
    _ = f m := hf.symm
    _ ≤ f m * ∏ i ∈ Finset.univ.erase m, f i :=
      le_mul_of_one_le_right (zero_le_one.trans (factor_ge _ _ _)) h
    _ = _ := Finset.mul_prod_erase _ f (Finset.mem_univ m)

/-- With no short or isolated word the unit-site comparison gives the
inverse-side error directly. In every other case the product of allowances
contains a spare factor equal to the side length. -/
theorem all_words (k : ℕ) (u v : CellPoly) :
    ∃ D : ℝ, 0 < D ∧ ∀ j (x : Fin k → CellSite j) (l : Fin k → Word j Slot),
      (∀ i, Admissible (x i) (l i)) →
      ‖Cloud.test u v (List.ofFn fun i => (S j Slot).W (l i)).prod -
        reference j u v (List.ofFn fun i => retain j (l i)).prod‖ ≤
        (D / (side j:ℝ)) * ∏ i, allowance j (marked x i) (l i) := by
  obtain ⟨A,hA,ha⟩ := Cloud.ordered_vacuum u v k 10
  obtain ⟨B,hB,hb⟩ := free_words k u v
  refine ⟨max A B,by positivity,fun j x l hl => ?_⟩
  have hn : 0 < (side j:ℝ) := by positivity
  by_cases he : ∀ i, marked x i = false ∧ (l i).length = 10
  · have hr : (fun i => retain j (l i)) = fun i => (Peak.F (W.index j)).W (l i) :=
      funext fun i => if_pos (he i).2
    have hw (i) : allowance j (marked x i) (l i) = 1 := by
      rw [allowance,factor,if_pos (he i),freeWeight,(he i).1]
      simp
    simp only [hr,hw,Finset.prod_const_one,mul_one,reference_apply,Cloud.test_apply]
    have hp : ∀ w ∈ List.ofFn l, w.length ≤ 10 := by
      intro w h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact (hl i).1
    have hg := ha j (List.ofFn l) (List.length_ofFn.le) hp
    simp only [Cloud.vacuum_scalar,Cloud.ordered,List.map_ofFn,Function.comp_def] at hg
    refine hg.trans ?_
    rw [←div_eq_mul_inv]
    exact (div_le_div_of_nonneg_left hA.le hn (side_le_t j)).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hn.le)
  refine (hb j x l hl).trans ?_
  simp only [allowance,Finset.prod_mul_distrib,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => freeWeight_nonneg _ _ _)
  calc
    _ ≤ max A B := le_max_right _ _
    _ = max A B / (side j:ℝ) * side j := (div_mul_cancel₀ _ hn.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (factor_gain (marked x) l he) (by positivity)

#print axioms factor_ge
#print axioms allowance_nonneg
#print axioms all_words
end ADM.Split.Moment
