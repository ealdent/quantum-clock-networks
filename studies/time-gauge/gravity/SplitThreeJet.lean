import SplitThreeBase

/-! # Extracting the last three coefficients before taking a commutator -/

noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ}

theorem jetBlock_eval {r : ℕ} {P : Chart n Slot} {x : Raw n} {b : ℝ}
    (h : Lead (fun t => P.eval (line x (diagStep n) t)) r b) :
    (jetBlock r P).eval x = b := by
  rw [jetBlock,Block.eval_scale,evaluated h,inv_mul_cancel_left₀]
  exact_mod_cast Nat.factorial_ne_zero r

theorem jet_act (j r : ℕ) (e : E) :
    (Repeat.act shiftTrace)^[r] (W.action e j) = (r.factorial:ℂ) • jet (W.index j) r e := by
  rw [W.action,(trace_system j).iter,jet,jetBlock,Block.wick_scale,Complex.ofReal_inv,
    Complex.ofReal_natCast,smul_smul,mul_inv_cancel₀,one_smul]
  exact_mod_cast Nat.factorial_ne_zero r

private theorem iter_sum {ι : Type} [Fintype ι] (r : ℕ) (P : Chart n Slot)
    (a : ι → ℝ) (Q : ι → Chart n Slot)
    (h : ∀ x, P.eval x = ∑ i, a i * (Q i).eval x) (x : Raw n) :
    ((traced (diagStep n))^[r] P).eval x =
      ∑ i, a i * ((traced (diagStep n))^[r] (Q i)).eval x := by
  induction r generalizing x with
  | zero => exact h x
  | succ r ih =>
    let v := diagStep n
    have h0 : line x v 0 = x := by funext i; simp [line]
    have h₁ := at_line x v ((traced v)^[r] P) 0
    have h₂ := HasDerivAt.fun_sum
      (A:=fun i t => a i * ((traced v)^[r] (Q i)).eval (line x v t))
      (u:=univ) (fun i _ => (at_line x v _ 0).const_mul (a i))
    simp only [v,ih] at h₁
    simpa only [Function.iterate_succ_apply',h0,v] using h₁.unique h₂

private theorem jet_sum {ι : Type} [Fintype ι] (r : ℕ) (P : Chart n Slot)
    (a : ι → ℝ) (Q : ι → Chart n Slot)
    (h : ∀ x, P.eval x = ∑ i, a i * (Q i).eval x) :
    (jetBlock r P).wick (Fock n) = ∑ i, (a i:ℂ) • (jetBlock r (Q i)).wick (Fock n) := by
  let S : Chart n Slot := Block.collect univ fun i => (jetBlock r (Q i)).scale (a i)
  suffices (jetBlock r P).wick (Fock n) = S.wick (Fock n) by
    simpa only [S,Block.wick_collect,Block.wick_scale] using this
  apply wick_ext
  intro x
  simp only [S,jetBlock,Block.eval_scale,Block.eval_collect,iter_sum r P a Q h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem jet_smear (n r : ℕ) (f : R) :
    jet n r (normal f) = smear n f (localJet r (.add kinetic potential)) := by
  let a := fun x : Cell n => (count n)⁻¹ * TorusSpace.eval (node n x) f
  let Q := expand n (.add kinetic potential)
  have h (x : Raw n) : (grid n (normal f)).eval x = ∑ i, a i * (Q i).eval x := by
    simp only [grid,Block.eval_scale,Block.eval_collect,normal,expand,Block.eval_prod,
      Block.eval_atom,mono,List.map_nil,List.prod_nil,mul_one,a,Q,Finset.mul_sum,mul_assoc]
    rfl
  rw [jet,jet_sum r _ a Q h,smear,Finset.smul_sum]
  simp only [a,Q,localJet,Complex.ofReal_mul,Complex.ofReal_inv,smul_smul]

theorem jet_six (n : ℕ) (f : R) : jet n 6 (normal f) = smear n f H6 :=
  jet_smear n 6 f

private theorem jet_plus (r : ℕ) (P Q : Chart n Slot) :
    (jetBlock r (P.plus Q)).wick (Fock n) =
      (jetBlock r P).wick (Fock n) + (jetBlock r Q).wick (Fock n) := by
  let S := fun b : Bool => if b then P else Q
  have h (u : Raw n) : (P.plus Q).eval u = ∑ b, (1 : ℝ) * (S b).eval u := by
    simp [S]
  simpa [S] using jet_sum r _ (fun _ => 1) S h

theorem jet_seven (n : ℕ) (f : R) :
    jet n 7 (normal f) = smear n f K7 + smear n f U7 := by
  have e (x : Cell n) : localJet 7 (.add kinetic potential) x = K7 x + U7 x := by
    simp only [K7,U7,localJet,expand,jet_plus]
  rw [jet_smear]
  simp only [smear,e,smul_add,Finset.sum_add_distrib]

theorem local_eight (x : Cell n) : localJet 8 (.add kinetic potential) x = K8 x := by
  apply wick_ext
  intro u
  apply jetBlock_eval
  simp only [eval_expand,eval_flatBlock]
  have h := (top_kinetic u x).add (top_potential u x)
  rwa [add_zero] at h

theorem jet_eight (n : ℕ) (f : R) : jet n 8 (normal f) = smear n f K8 := by
  rw [jet_smear]
  simp only [smear,local_eight]

theorem jet_nine (n : ℕ) (f : R) : jet n 9 (normal f) = 0 := by
  have e (x : Cell n) : localJet 9 (.add kinetic potential) x = 0 := by
    apply wick_zero
    intro u
    apply jetBlock_eval
    simp only [eval_expand]
    exact Lead.higher ((top_kinetic u x).add (top_potential u x)) (by decide)
  rw [jet_smear]
  simp only [smear,e,smul_zero,Finset.sum_const_zero]

#print axioms jetBlock_eval
#print axioms jet_act
#print axioms jet_smear
#print axioms jet_six
#print axioms jet_seven
#print axioms local_eight
#print axioms jet_eight
#print axioms jet_nine

end ADM.Split.Three
