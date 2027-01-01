import SplitThreeContraction
import SplitThreeSupportJet

/-! # Site sums of the two highest kinetic responses -/

noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ}

private theorem commute_sites {x y : Cell n} (h : x ≠ y)
    {P Q : Chart n Slot} (hp : P.On (central x)) (hq : Q.On (central y)) :
    Repeat.act (P.wick (Fock n)) (Q.wick (Fock n)) = 0 := by
  rw [act_def,Block.wick,Block.wick,Finset.sum_mul,Finset.mul_sum]
  apply smul_eq_zero_of_right
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases p : P.c i = 0
  · simp [p]
  by_cases q : Q.c j = 0
  · simp [q]
  have e := (Fock n).commutes (P.w i) (Q.w j) (by
    intro a ha b hb
    apply sub_eq_zero.mp
    rw [W.quantum_law n Slot]
    simp [symp,hp i hi p a ha,hq j hj q b hb,h])
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,e,smul_comm]

theorem local_K8 (x : Cell n) : localJet 8 kinetic x = K8 x := by
  apply wick_ext
  intro u
  apply jetBlock_eval
  simp only [eval_expand,eval_flatBlock]
  exact top_kinetic u x

private theorem smear_left (n : ℕ) (f : R) (O : Cell n → End) (Y : End) :
    Repeat.act (smear n f O) Y =
      (count n:ℂ)⁻¹ • ∑ x, (TorusSpace.eval (node n x) f:ℂ) • Repeat.act (O x) Y := by
  rw [act_flip,smear,map_smul,map_sum]
  simp only [map_smul]
  simp only [act_flip Y,smul_neg,Finset.sum_neg_distrib,neg_neg]

private theorem smear_pair (f g : R) (A B : Cell n → End)
    (h : ∀ x y, x ≠ y → Repeat.act (A x) (B y) = 0) :
    Repeat.act (smear n f A) (smear n g B) =
      (count n:ℂ)⁻¹ • ∑ x, (TorusSpace.eval (node n x) f:ℂ) •
      ((count n:ℂ)⁻¹ • ((TorusSpace.eval (node n x) g:ℂ) • Repeat.act (A x) (B x))) := by
  rw [smear_left,smear]
  apply congrArg (_ • ·)
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul,map_sum,Finset.sum_eq_single_of_mem x (Finset.mem_univ _),map_smul]
  intro y _ hy
  rw [map_smul,h x y (Ne.symm hy),smul_zero]

private theorem jets_off (r t : ℕ) (e : E)
    (h : ∀ x : Cell n, (expand n e x).On (central x))
    (x y : Cell n) (he : x ≠ y) :
    Repeat.act (localJet r e x) (localJet t e y) = 0 := by
  unfold localJet
  exact commute_sites (P:=jetBlock r (expand n e x)) (Q:=jetBlock t (expand n e y)) he
    (central_jet r (h x)) (central_jet t (h y))

theorem act_88 (n : ℕ) (f g : R) :
    Repeat.act (smear n f K8) (smear n g K8) = 0 := by
  have h (x y : Cell n) (he : x ≠ y) : Repeat.act (K8 x) (K8 y) = 0 := by
    rw [←local_K8,←local_K8]
    exact jets_off 8 8 kinetic fit_kinetic x y he
  rw [smear_pair f g K8 K8 h]
  simp [act_def]

theorem act_77 (n : ℕ) (f g : R) :
    Repeat.act (smear n f K7) (smear n g K7) = 0 := by
  have h (x y : Cell n) (he : x ≠ y) : Repeat.act (K7 x) (K7 y) = 0 := by
    unfold K7
    exact jets_off 7 7 kinetic fit_kinetic x y he
  rw [smear_pair f g K7 K7 h]
  simp [act_def]

theorem act_87 (n : ℕ) (f g : R) :
    Repeat.act (smear n f K8) (smear n g K7) =
      Repeat.act (smear n g K8) (smear n f K7) := by
  have h (x y : Cell n) (he : x ≠ y) : Repeat.act (K8 x) (K7 y) = 0 := by
    unfold K7
    rw [←local_K8]
    exact jets_off 8 7 kinetic fit_kinetic x y he
  rw [smear_pair f g K8 K7 h,smear_pair g f K8 K7 h]
  apply congrArg (_ • ·)
  apply Finset.sum_congr rfl
  intro x _
  module

theorem vac_78t (n : ℕ) (f g h : R) :
    vacuum (Repeat.act (smear n f K7) (Repeat.act (smear n g K8) (smear n h trans))) = 0 := by
  rw [smear_left,smear_left,smear]
  simp only [map_smul,map_sum,act_8t,vac_7p,smul_zero,Finset.sum_const_zero]

theorem vac_t8t (n : ℕ) (f g h : R) :
    vacuum (Repeat.act (smear n f trans) (Repeat.act (smear n g K8) (smear n h trans))) = 0 := by
  rw [smear_left,smear_left,smear]
  simp only [map_smul,map_sum,act_8t,act_tp,smul_zero,Finset.sum_const_zero,map_zero]

theorem vac_87t (n : ℕ) (f g h : R) :
    vacuum (Repeat.act (smear n f K8) (Repeat.act (smear n g K7) (smear n h trans))) =
      (6:ℂ) * ∑ x : Cell n, ((TorusSpace.eval (node n x) f:ℂ) *
        (TorusSpace.eval (node n x) g:ℂ) * (TorusSpace.eval (node n x) h:ℂ)) := by
  rw [smear_left,smear_left,smear]
  simp only [map_smul,map_sum,local_87t,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · have hn : (count n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (count_pos n).ne'
      simp only [and_self,↓reduceIte]
      field_simp
    intro y _ hy
    simp [Ne.symm hy]
  intro y _ hy
  simp [Ne.symm hy]

#print axioms local_K8
#print axioms act_88
#print axioms act_77
#print axioms act_87
#print axioms vac_78t
#print axioms vac_t8t
#print axioms vac_87t

end ADM.Split.Three
