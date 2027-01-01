import TorusFluctUnitBase
import TorusShellSlice
import TorusQuadraticTestBase

/-! # Exact slot independence for a bounded probe on the whole product -/

noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space vacuum)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

open AntiWick.Infinite (law plane coordinate coeff coeff_measurable matrix matrix_one
  coeff_add operator_matrix operator_positive)
open AntiWick.Infinite.Quadrature.Scale (occ occ_iff coeff_occ)
open AntiWick.Infinite.Shell (resample)

private def wave (n : ℕ) (w : ℂ) : ℂ := w^n / (Real.sqrt (n.factorial:ℝ) : ℂ)

private theorem wave_pair (n m : ℕ) :
    (∫ w, wave n w * conj (wave m w) ∂plane) = if n = m then 1 else 0 := by
  let i : AllMode := .inl 0
  have h : Measurable (fun w => wave n w * conj (wave m w)) := by
    unfold wave
    fun_prop
  rw [← coordinate i,integral_map (measurable_pi_apply i).aemeasurable h.aestronglyMeasurable]
  simpa only [matrix,coeff_occ,occ_iff,Complex.ofReal_one,mul_one,wave] using
    matrix_one (occ i n) (occ i m)

private theorem rest_coeff {i : AllMode} {μ : AllOcc} (h : i ∉ μ)
    (z : AllMode → ℂ) (w : ℂ) : coeff μ (Function.update z i w) = coeff μ z := by
  suffices Bargmann.mono μ (Function.update z i w) = Bargmann.mono μ z by rw [coeff,coeff,this]
  induction μ using Multiset.induction_on with
  | empty => rfl
  | cons j μ ih =>
    obtain ⟨hj,ht⟩ := not_or.mp (mt Multiset.mem_cons.mpr h)
    rw [Bargmann.mono_cons,Bargmann.mono_cons,ih ht,Function.update_of_ne (Ne.symm hj)]

private theorem seat_coeff (i : AllMode) (n : ℕ) (r : Rest i)
    (z : AllMode → ℂ) (w : ℂ) :
    coeff (seat i n r) (Function.update z i w) = wave n w * coeff r.val z := by
  have hd : Disjoint (occ i n).toFinset r.val.toFinset := by
    refine Finset.disjoint_left.mpr fun j hj hj' => ?_
    have he := (Multiset.mem_replicate.mp (Multiset.mem_toFinset.mp hj)).2
    subst j
    exact r.property (Multiset.mem_toFinset.mp hj')
  rw [show seat i n r = occ i n + r.val from rfl,coeff_add hd,coeff_occ,
    Function.update_self,rest_coeff r.property]
  rfl

/-- An arbitrary spectator symbol has the same diagonal block at every occupation
and all its off-diagonal blocks vanish. -/
theorem independent_block {i : AllMode} {C : Probe AllMode}
    (hi : ∀ z w, C.value (Function.update z i w) = C.value z)
    (n m : ℕ) (r s : Rest i) :
    ⟪basis AllMode (seat i n r), C.op (basis AllMode (seat i m s))⟫_ℂ =
      if n = m then matrix C.value r.val s.val else 0 := by
  let g (z : AllMode → ℂ) := coeff r.val z * (C.value z : ℂ) * conj (coeff s.val z)
  let h (w : ℂ) := wave n w * conj (wave m w)
  have hm : Measurable (fun z => coeff (seat i n r) z * (C.value z:ℂ) *
      conj (coeff (seat i m s) z)) :=
    ((coeff_measurable _).mul (Complex.continuous_ofReal.measurable.comp C.measurable)).mul
      (continuous_star.measurable.comp (coeff_measurable _))
  have hs : (∫ p, g p.1 * h p.2 ∂(law AllMode).prod plane) =
      if n = m then matrix C.value r.val s.val else 0 := by
    rw [integral_prod_mul g h,show (∫ w, h w ∂plane) = _ from wave_pair n m]
    simp only [mul_ite,mul_one,mul_zero,matrix,g]
  rw [Probe.op,operator_matrix,matrix,← hs]
  conv_lhs =>
    rw [← (resample i).map_eq,
      integral_map (resample i).measurable.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only [g,h]
  rw [seat_coeff,seat_coeff,hi,map_mul]
  ring

theorem E_commutes {i : AllMode} {C : Probe AllMode}
    (hi : ∀ z w, C.value (Function.update z i w) = C.value z) (n m : ℕ) :
    C.op * E i n m = E i n m * C.op := by
  apply on_seats i
  intro k s
  apply lp.ext
  funext μ
  obtain ⟨l,r,rfl⟩ := seats_cover i μ
  rw [← basis_left,← basis_left,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.adjoint_inner_left (E i n m),E_adjoint,E_basis,E_basis]
  by_cases hk : k = m
  · subst k
    by_cases hl : l = n
    · subst l
      rw [if_pos rfl,if_pos rfl,independent_block hi,independent_block hi,if_pos rfl,if_pos rfl]
    rw [if_pos rfl,if_neg hl,independent_block hi,if_neg hl,inner_zero_left]
  by_cases hl : l = n
  · rw [if_neg hk,if_pos hl,map_zero,inner_zero_right,independent_block hi,if_neg (Ne.symm hk)]
  rw [if_neg hk,if_neg hl,map_zero,inner_zero_right,inner_zero_left]

private theorem E_expect_eq {i : AllMode} {C : Probe AllMode}
    (hi : ∀ z w, C.value (Function.update z i w) = C.value z)
    (n m : ℕ) (x : Space) :
    ⟪E i n m x,C.op (E i n m x)⟫_ℂ = ⟪x,E i m m (C.op x)⟫_ℂ := by
  rw [← ContinuousLinearMap.mul_apply,E_commutes hi,ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.adjoint_inner_right,E_adjoint,
    ← ContinuousLinearMap.mul_apply,E_mul,if_pos rfl]

/-- A fixed spectator cost cannot increase after changing one selected occupation. -/
theorem E_expect_le {i : AllMode} {C : Probe AllMode} (hc : ∀ z, 0 ≤ C.value z)
    (hi : ∀ z w, C.value (Function.update z i w) = C.value z)
    (n m : ℕ) (x : Space) : expect C.op (E i n m x) ≤ expect C.op x := by
  have hp : 0 ≤ expect C.op (x - E i m m x) :=
    operator_positive C.value C.measurable C.bounded hc _
  have h1 : ⟪E i m m x,C.op x⟫_ℂ = ⟪x,E i m m (C.op x)⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,E_adjoint]
  have h2 : C.op (E i m m x) = E i m m (C.op x) := by
    rw [← ContinuousLinearMap.mul_apply,E_commutes hi,ContinuousLinearMap.mul_apply]
  rw [expect,map_sub,inner_sub_left,inner_sub_right,inner_sub_right,E_expect_eq hi,h1,h2,
    sub_self,sub_zero,Complex.sub_re] at hp
  rw [expect,expect,E_expect_eq hi]
  exact sub_nonneg.mp hp

#print axioms independent_block
#print axioms E_commutes
#print axioms E_expect_le

end ADM.Quantum.Osgood.Fluct
