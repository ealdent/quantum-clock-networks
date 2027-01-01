import SplitThreeTrans

/-! # Local commutators with the metric transverse to the lapse wave -/

noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ}

def qp (x : Cell n) (i j k l : I) :=
  (axisBlock x false i j).prod (axisBlock x true k l)

def turnBlock (x : Cell n) : Chart n Slot :=
  ((((((((qp x 0 0 0 0).scale (-6)).plus ((qp x 1 1 0 0).scale (-5))).plus
    (qp x 1 1 1 1)).plus ((qp x 1 1 2 2).scale (-1))).plus
    ((qp x 2 2 0 0).scale (-5))).plus ((qp x 2 2 1 1).scale (-1))).plus
    (qp x 2 2 2 2)).plus ((qp x 1 2 1 2).scale 4)

theorem eval_turnBlock (u : Raw n) (x : Cell n) :
    (turnBlock x).eval u = turn (metricAt u x) (momentumAt u x) := by
  simp only [turnBlock,qp,Block.eval_plus,Block.eval_scale,Block.eval_prod,axis_eval,
    metricAt,momentumAt,turn,sub_eq_add_neg,neg_mul,one_mul]

theorem act_7t (x y : Cell n) :
    Repeat.act (K7 x) (trans y) =
      -(((if x = y then count n else 0 : ℝ) : ℂ) • (turnBlock x).wick (Fock n)) := by
  rw [act_flip,K7,localJet,(varies_trans y).wick,←Block.wick_scale]
  apply congrArg Neg.neg
  apply wick_ext
  intro u
  rw [eval_turn,Block.eval_scale,eval_turnBlock]

theorem act_8t (x y : Cell n) :
    Repeat.act (K8 x) (trans y) =
      ((2 * (if x = y then count n else 0 : ℝ) : ℝ) : ℂ) •
        (Fock n).φ (x,(0,0),true) := by
  let a := if x = y then count n else 0
  have z : (Block.atom (-2*a) [(x,(0,0),true)]).wick (Fock n) =
      -(((2*a:ℝ):ℂ) • (Fock n).φ (x,(0,0),true)) := by
    simp [neg_mul]
  rw [act_flip,K8,(varies_trans y).wick,neg_eq_iff_eq_neg,←z]
  apply wick_ext
  intro u
  have e : line u (tstep y) 0 = u := by funext b; simp [line]
  have h := at_line u (tstep y) (flatBlock x) 0
  rw [e] at h
  simp only [eval_flatBlock,momentum_turn,flat_shift] at h
  simp only [mul_assoc] at h
  have h' : (traced (tstep y) (flatBlock x)).eval u = a * (-2 * momentumAt u x 0 0) :=
    h.unique (((hasDerivAt_id' (0:ℝ)).mul_const _).const_add _ |>.congr_deriv (one_mul _))
  rw [h',Block.eval_atom]
  simp [mono,momentumAt]
  ring

private theorem vacuum_wick (P : Chart n Slot) :
    vacuum (P.wick (Fock n)) = (P.eval 0:ℂ) := by
  rw [Block.wick,map_sum,Block.eval,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,Complex.ofReal_mul]
  apply congrArg ((P.c i:ℂ) * ·)
  cases P.w i with
  | nil =>
    rw [Family.W_nil,vact,Module.End.one_apply,Grid.gram_unit,MvPolynomial.coeff_zero_one]
    simp [mono]
  | cons a l =>
    rw [vact,Fock,W.system,Wave.Frame.vacuum,mono_cons]
    simp

theorem vac_7p (x y : Cell n) :
    vacuum (Repeat.act (K7 x) ((Fock n).φ (y,(0,0),true))) = 0 := by
  rw [act_flip,K7,localJet,(varies_raw _).wick,map_neg,vacuum_wick]
  let v : Raw n := symp n (y,(0,0),true)
  have e : line (0 : Raw n) v 0 = 0 := by funext b; simp [line]
  have h := at_line (0 : Raw n) v (jetBlock 7 (expand n kinetic x)) 0
  rw [e] at h
  have z (t : ℝ) : (jetBlock 7 (expand n kinetic x)).eval (line 0 v t) = 0 := by
    rw [eval_seven]
    simp [firstK,flat,momentumAt,line,v,symp]
  simp only [z] at h
  have hv := h.unique (hasDerivAt_const _ _)
  rw [hv,Complex.ofReal_zero,neg_zero]

theorem act_tp (x y : Cell n) :
    Repeat.act (trans x) ((Fock n).φ (y,(0,0),true)) = 0 := by
  rw [varies_trans x]
  simp +decide [tstep,symp]

#print axioms qp
#print axioms turnBlock
#print axioms eval_turnBlock
#print axioms act_7t
#print axioms act_8t
#print axioms vac_7p
#print axioms act_tp

end ADM.Split.Three
