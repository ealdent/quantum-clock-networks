import Formal.ClockIntervenePlusDeferred

/-! The fresh classical reference gives one double click per m cubed at every setting. Calculate the tested imitation without dropping failed trials. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Filter
open scoped Classical
variable {I : Type}
open Pattern Correlation

theorem base_fixed (t : ℝ) (q : Question l) :
    drive H K t q (base m) = base m := by
  funext x y
  by_cases h : x = y
  · subst y
    simp only [drive,Pulse.kick,Function.comp_apply,Pulse.wave_unit,one_mul]
  simp [driven,base,h]

theorem entry (a b c d : Fin m) :
    freshSource (Fin m) ((a,b),c,d) ((a,b),c,d) *
    outer (Pattern.aligned m) ((a,b),c,d) ((a,b),c,d) =
    if a = b ∧ a = c ∧ a = d then ((m:ℂ)⁻¹)^4 else 0 := by
  split
  · rename_i h
    obtain ⟨rfl,rfl,rfl⟩ := h
    simp only [freshSource,tensor,withProgram,outer,Pattern.aligned,order,
      Equiv.coe_fn_symm_mk,wavePair,if_true,map_mul]
    have g := norm_amp (I := Fin m)
    simp only [Fintype.card_fin] at g
    rw [← g]
    ring
  rename_i h
  simp only [freshSource,tensor,withProgram,outer,Pattern.aligned,order,
    Equiv.coe_fn_symm_mk,wavePair]
  split_ifs <;> simp_all

theorem reference [NeZero m] :
    (Pattern.response m).output (base m) (true,true) = ((m:ℝ)⁻¹)^3 := by
  have b : weight (base m) (outer (Pattern.aligned m)) = ((m:ℂ)⁻¹)^3 := by
    simp only [weight,base,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
    simp only [Fintype.sum_prod_type,entry,ite_and,sum_ite_irrel,sum_ite_eq,mem_univ,if_true,sum_const_zero]
    simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    have n : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    field_simp
  rw [Detector.output,Pattern.event,b]
  conv_rhs => rw [← ofReal_re (((m:ℝ)⁻¹)^3)]
  push_cast
  rfl

theorem classical_success [NeZero m] (q : Question (2*m)) (t : ℝ) :
    result (Pattern.response m) H K t (conditioned m (2*m)) (some (q,true,true)) =
    (portion (2*m))^2 * ((m:ℝ)⁻¹)^3 := by
  rw [result,scale _ _ _ _ six_inputs.2,law _ _ _ _ (fresh _ _ _ _),base_fixed,reference]
  ring

theorem honest_success [NeZero m] (i : Fin (2*m)) :
    result (Pattern.response m) (fun x => P x.1) (fun x => Q x.1) (Pattern.tick m)
      (prepare (2*m) false false (freshSource (Fin m))) (some ((i,i),true,true)) =
      portion (2*m) * if m ∣ i.val then 1/((m:ℝ)*m) else 0 := by
  rw [ideal _ _ _ _ fresh_valid.1,withFailure,one_mul]
  change record m (2*m) false false ((i,i),true,true) = _
  rw [transcript,included,on_diagonal]

theorem numbers :
    let T := Pattern.response 3
    let S := result T (fun x => P x.1) (fun x => Q x.1) (Pattern.tick 3)
      (prepare 6 false false (freshSource (Fin 3)))
    let W := result T H K (Pattern.tick 3) (conditioned 3 6)
    S (some ((0,0),true,true)) = 108/34992 ∧
    S (some ((1,1),true,true)) = 0 ∧
    W none = 35/36 ∧
    ∀ q : Question 6, W (some (q,true,true)) = 1/34992 := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · have h := honest_success (m := 3) 0
    norm_num [portion_eq] at h ⊢
    exact h
  · have h := honest_success (m := 3) 1
    norm_num [portion_eq] at h
    exact h
  · rw [result,three]
    norm_num
  intro q
  have h := classical_success (m := 3) q (Pattern.tick 3)
  norm_num [portion_eq] at h
  exact h

end Filter
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
