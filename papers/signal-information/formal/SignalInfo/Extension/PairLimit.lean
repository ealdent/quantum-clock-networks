import SignalInfo.Extension.NormLimit

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

open scoped InnerProductSpace
open ContinuousLinearMap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {m : ℕ} (b : HilbertBasis ℕ ℂ H)

theorem liftDiagonal (M : CMat (Fin m)) (x : H) (i : Fin m) :
    ⟪b i, liftHom b m M x⟫_ℂ = ∑ j, M i j * ⟪b j,x⟫_ℂ := by
  change ⟪b i,liftM b M x⟫_ℂ = _
  simp [liftApply,inner_sum,inner_smul_right,orthonormal_iff_ite.mp b.orthonormal,Fin.val_inj]

theorem liftZero (M : CMat (Fin m)) (x : H) (i : ℕ) (h : ¬ i < m) :
    ⟪b i, liftHom b m M x⟫_ℂ = 0 := by
  change ⟪b i,liftM b M x⟫_ℂ = _
  have t (j : Fin m) : i ≠ j.val := fun e => h (e.symm ▸ j.isLt)
  simp [liftApply,inner_sum,inner_smul_right,orthonormal_iff_ite.mp b.orthonormal,t]

theorem liftPair (M : CMat (Fin m)) (A : H →L[ℂ] H) :
    diagTrace b (liftHom b m M * A) = (cornerOp b A m * M).trace.re := by
  rw [trace_mul_comm,diagTrace,tsum_eq_sum (s := range m) (by
    intro i hi
    rw [ContinuousLinearMap.mul_apply,liftZero b M _ i (mt mem_range.mpr hi),Complex.zero_re]),
    Finset.sum_range,Matrix.trace,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.mul_apply,liftDiagonal b M _ i,diag_apply,Matrix.mul_apply]
  rfl

variable {b} {X : H →L[ℂ] H}
theorem traceSandwich (a : 0 ≤ X) (s : HS b (CFC.sqrt X)) (T : H →L[ℂ] H) :
    HasSum (fun i => (⟪CFC.sqrt X (b i),T (CFC.sqrt X (b i))⟫_ℂ).re)
      (diagTrace b (T * X)) := by
  have t := traceSwap s (s.left T)
  rw [mul_assoc,CFC.sqrt_mul_sqrt_self _ a] at t
  apply t.congr_fun
  intro i
  rw [ContinuousLinearMap.mul_apply,← adjoint_inner_left (CFC.sqrt X),saRoot]

theorem pairLimit (a : 0 ≤ X) (s : HS b (CFC.sqrt X)) {F : ℕ → H →L[ℂ] H}
    {T : H →L[ℂ] H} (h : Tendsto F atTop (𝓝 T)) :
    Tendsto (fun m => diagTrace b (F m * X)) atTop (𝓝 (diagTrace b (T * X))) := by
  let v (i : ℕ) := CFC.sqrt X (b i)
  let f (A : H →L[ℂ] H) (i : ℕ) := (⟪v i,A (v i)⟫_ℂ).re
  have l (i : ℕ) : Tendsto (fun m => f (F m) i) atTop (𝓝 (f T i)) :=
    (Complex.continuous_re.tendsto _).comp
      (tendsto_const_nhds.inner (((show Continuous (fun A : H →L[ℂ] H => A (v i)) by fun_prop).tendsto T).comp h))
  have e (A) : diagTrace b (A * X) = ∑' i, f A i := (traceSandwich a s A).tsum_eq.symm
  simp_rw [e]
  apply tendsto_tsum_of_dominated_convergence (Summable.mul_left (‖T‖+1) s) l
  filter_upwards [h.norm.eventually (gt_mem_nhds (show ‖T‖ < ‖T‖+1 by linarith))] with m hm i
  unfold f
  rw [Real.norm_eq_abs]
  have r := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (v i) (F m (v i)))
  refine r.trans ((mul_le_mul_of_nonneg_left ((F m).le_of_opNorm_le hm.le (v i))
    (norm_nonneg _)).trans ?_)
  change _ ≤ _ * ‖v i‖^2
  exact le_of_eq (by ring)

end SignalRead.Extension
