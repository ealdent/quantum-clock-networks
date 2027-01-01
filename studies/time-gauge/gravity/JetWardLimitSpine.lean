import JetWardLimitIndex

/-! # Spatial and smearing hypotheses for chains of every length -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 2250000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {A : Scheme E} {k n : ℕ} {P : OpNet E}

theorem Degree.row (hd : Degree A k P) (x : E n) :
    ∃ z : E n, ∀ y, ⟪x,P n y⟫_ℝ = ⟪z,y⟫_ℝ := by
  induction hd with
  | word xs => exact ⟨_,raw_adj A xs n x⟩
  | sub _ _ ih ik =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨w,hw⟩ := ik
    exact ⟨z-w,fun y => by simp only [Pi.sub_apply,LinearMap.sub_apply,inner_sub_right,
      inner_sub_left,hz,hw]⟩

theorem Smeared.index_row (ha : Smeared A) (k : ℕ) (f : Fin (k+1) → R)
    (i : Fin (k+1)) (x y : E n) :
    Small (fun g => ⟪x,index A k (Function.update f i g) n y⟫_ℝ) := by
  induction k generalizing x y with
  | zero =>
    have h : i = 0 := by omega
    subst i
    simp only [index,Function.update_self]
    exact ha n x y
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      obtain ⟨w,hw⟩ := (index_degree A k (Fin.tail f)).row x
      simp only [index,Fin.tail_update_zero,Function.update_self,comm,Pi.sub_apply,
        LinearMap.sub_apply,Pi.mul_apply,Module.End.mul_apply,inner_sub_right,hw]
      exact (ha n x _).sub (ha n w y)
    | succ i =>
      simp only [index,Fin.tail_update_succ,Function.update_of_ne (Fin.succ_ne_zero i).symm,
        comm,Pi.sub_apply,LinearMap.sub_apply,Pi.mul_apply,Module.End.mul_apply,inner_sub_right,
        normal,← Stage.symm]
      exact (ih _ i _ y).sub (ih _ i x _)

theorem Smeared.spine_regular (ha : Smeared A) (k : ℕ) : Regular (spine A k) :=
  fun n f i v => ha.index_row k f i v (A n).seed

theorem index_motion {u : R} {D : Module.End ℝ (E n)} (hd : (A n).SpatialAction u D)
    (k : ℕ) (f : Fin (k+1) → R) (x : E n) :
    D (index A k f n x) = index A k f n (D x) +
      ∑ i, index A k (Function.update f i (Stage.rho u (f i))) n x := by
  induction k generalizing x with
  | zero =>
    rw [Fin.sum_univ_one]
    simp only [index,Function.update_self,normal,hd.mixed]
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have he (i : Fin (k+1)) : f i.succ = Fin.tail f i := rfl
    simp only [index,Fin.tail_update_zero,Fin.tail_update_succ,Function.update_self,
      Function.update_of_ne (Fin.succ_ne_zero _).symm,he,comm,normal,
      Pi.sub_apply,LinearMap.sub_apply,Pi.mul_apply,Module.End.mul_apply,
      map_sub,hd.mixed,ih,map_add,map_sum,Finset.sum_sub_distrib]
    abel

theorem spine_motion {u : R} {D : Module.End ℝ (E n)} (hd : (A n).SpatialAction u D)
    (k : ℕ) (f : Fin (k+1) → R) :
    D (spine A k n f) = response (fun _ => 1/2) u (spine A k n) f := by
  simp only [spine_apply,state,index_motion hd,hd.initial,map_zero,zero_add,response,Stage.rho]

theorem Covariant.spine_spatial (ha : Covariant A) (k : ℕ) : Spatial (spine A k) := by
  intro u _ f g
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  obtain ⟨D,hd⟩ := ha n u
  rw [← spine_motion hd,← spine_motion hd,hd.skew]

#print axioms Smeared.spine_regular
#print axioms Covariant.spine_spatial
end ADM.Quantum.JetWard.Regulated
