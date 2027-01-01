import SplitThreeKinetic

/-! # Exact transverse translations of the kinetic coefficients -/

noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ}

def tdir (i j : I) : ℝ := if i = j ∧ i ≠ 0 then 1 else 0

def turn (X P : Tensor ℝ) :=
  -6 * (X 0 0 * P 0 0) +
  (-5) * (X 1 1 * P 0 0) + X 1 1 * P 1 1 - X 1 1 * P 2 2 +
  (-5) * (X 2 2 * P 0 0) - X 2 2 * P 1 1 + X 2 2 * P 2 2 +
  4 * (X 1 2 * P 1 2)

theorem turn_shift (X P : Tensor ℝ) (hX : ∀ i j, X i j = X j i)
    (hP : ∀ i j, P i j = P j i) (t : ℝ) :
    firstK X (fun i j => P i j + t * tdir i j) = firstK X P + t * turn X P := by
  simp +decide [firstK,flat,firstLower,turn,tdir,Fin.sum_univ_three,
    hX 1 0,hX 2 0,hX 2 1,hP 1 0,hP 2 0,hP 2 1]
  ring

theorem flat_shift (P : Tensor ℝ) (t : ℝ) :
    flat (fun i j => P i j + t * tdir i j) = flat P + t * (-2 * P 0 0) := by
  simp +decide [flat,tdir,Fin.sum_univ_three]
  ring

theorem varies_raw (a : Addr n Slot) :
    Varies (Fock n) ((Fock n).φ a) (symp n a) := by
  intro b
  rw [act_def,Family.ccr,W.quantum_law n Slot,smul_smul,←mul_assoc,neg_mul,
    Complex.I_mul_I,neg_neg,one_mul]

def tstep (x : Cell n) : Raw n :=
  fun a => symp n (x,(1,1),false) a + symp n (x,(2,2),false) a

theorem varies_trans (x : Cell n) : Varies (Fock n) (trans x) (tstep x) := by
  intro a
  rw [trans,act_flip,map_add,act_flip,act_flip _ ((Fock n).φ (x,(2,2),false)),
    neg_add,neg_neg,neg_neg,varies_raw,varies_raw,tstep,Complex.ofReal_add,add_smul]

theorem metric_turn (u : Raw n) (x y : Cell n) (t : ℝ) :
    metricAt (line u (tstep y) t) x = metricAt u x := by
  funext i j
  simp [metricAt,line,tstep,symp]

theorem momentum_turn (u : Raw n) (x y : Cell n) (t : ℝ) :
    momentumAt (line u (tstep y) t) x =
    fun i j => momentumAt u x i j + (t * (if x = y then count n else 0)) * tdir i j := by
  funext i j
  by_cases h : x = y
  · subst y
    fin_cases i <;> fin_cases j <;> simp +decide [momentumAt,line,tstep,symp,tdir] <;> ring
  · simp [momentumAt,line,tstep,symp,h,Ne.symm h]

theorem eval_turn (u : Raw n) (x y : Cell n) :
    (traced (tstep y) (jetBlock 7 (expand n kinetic x))).eval u =
      (if x = y then count n else 0) * turn (metricAt u x) (momentumAt u x) := by
  have e : line u (tstep y) 0 = u := by funext a; simp [line]
  have hX : ∀ i j, metricAt u x i j = metricAt u x j i := by
    intro i j; rw [metricAt,metricAt,add_comm]
  have hP : ∀ i j, momentumAt u x i j = momentumAt u x j i := by
    intro i j; rw [momentumAt,momentumAt,add_comm]
  have h := at_line u (tstep y) (jetBlock 7 (expand n kinetic x)) 0
  rw [e] at h
  simp only [eval_seven,metric_turn,momentum_turn,turn_shift _ _ hX hP] at h
  simp only [mul_assoc] at h
  exact h.unique (((hasDerivAt_id' (0:ℝ)).mul_const _).const_add _ |>.congr_deriv
    (one_mul _))

#print axioms tdir
#print axioms turn
#print axioms turn_shift
#print axioms flat_shift
#print axioms varies_raw
#print axioms tstep
#print axioms varies_trans
#print axioms metric_turn
#print axioms momentum_turn
#print axioms eval_turn

end ADM.Split.Three
