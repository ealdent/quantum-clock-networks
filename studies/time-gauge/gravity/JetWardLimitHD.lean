import JetWardLimitMixed

/-! # The weak spatial-generator interface and the excited second moment -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 1700000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {A : Scheme E} {D : OpNet E} {j : ℕ} {u : R}

theorem Covariant.weak (ha : Covariant A) (j : ℕ) : WeakHD A j := by
  intro h
  choose D hd using fun n => ha n h
  refine ⟨D,fun n => (hd n).skew,?_,?_⟩
  · intro v w e hv
    have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    simpa only [Stage.word,fun n => (hd n).initial,inner_zero_right]
      using (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))
  · intro f v w _ _
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    simp only [comm,normal,Pi.sub_apply,LinearMap.sub_apply,Pi.mul_apply,Module.End.mul_apply,
      (hd n).mixed,add_sub_cancel_left,sub_self,inner_zero_right]

def shifted (A : Scheme E) (k : ℕ) (u : R) (f : Fin (k+1) → R) : OpNet E :=
  ∑ i, index A k (Function.update f i (Stage.rho u (f i)))

theorem shifted_succ (A : Scheme E) (k : ℕ) (u : R) (f : Fin (k+2) → R) :
    shifted A (k+1) u f =
      comm (normal A (Stage.rho u (f 0))) (index A k (Fin.tail f)) +
      comm (normal A (f 0)) (shifted A k u (Fin.tail f)) := by
  rw [shifted,Fin.sum_univ_succ]
  have he (i : Fin (k+1)) : f i.succ = Fin.tail f i := rfl
  simp only [shifted,index,Fin.tail_update_zero,Fin.tail_update_succ,Function.update_self,
    Function.update_of_ne (Fin.succ_ne_zero _).symm,he,comm,Finset.mul_sum,Finset.sum_mul,
    Finset.sum_sub_distrib]

theorem Mixed.index_response (hm : Mixed A j u D) (k : ℕ) (hk : k+1 ≤ 2*j)
    (f : Fin (k+1) → R) :
    Responds A D j (k+1) (index A k f) (shifted A k u f) := by
  induction k with
  | zero =>
    rw [shifted,Fin.sum_univ_one,index,index,Function.update_self]
    exact hm.normal _
  | succ k ih =>
    rw [shifted_succ,index]
    simpa only [Nat.add_comm 1 (k+1)] using
      (hm.normal (f 0)).commutator (ih (by omega) (Fin.tail f)) (by omega)

theorem shifted_state (A : Scheme E) (k : ℕ) (u : R) (f : Fin (k+1) → R) (n : ℕ) :
    state A (shifted A k u f) n = response (fun _ => 1/2) u (spine A k n) f := by
  simp only [shifted,spine_apply,state,Finset.sum_apply,LinearMap.sum_apply,response,Stage.rho]

theorem WeakHD.spine_full {k : ℕ} (hw : WeakHD A (k+1)) :
    FullSpatial (spine A k) := by
  intro h f g
  obtain ⟨D,hd⟩ := hw h
  have h₁ := hd.index_response k (by omega) f
  have h₂ := hd.index_response k (by omega) g
  simpa only [shifted_state] using h₁.test h₂ hd

theorem WeakHD.spine_space {k : ℕ} (hw : WeakHD A (k+1)) :
    Spatial (spine A k) := fun h _ => hw.spine_full h

#print axioms Covariant.weak
#print axioms WeakHD.spine_space
end ADM.Quantum.JetWard.Regulated
