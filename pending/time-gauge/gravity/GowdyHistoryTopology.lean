import GowdyHistoryQuotient

/-! # The averaging map has dense graph in the history L² topology

An average held fixed over a growing interval costs arbitrarily little
L² norm. This separates the norm of the averaged physical quotient
from the kinematical quotient seminorm. -/
noncomputable section
namespace ADM.Gowdy.History.Dynamics
open MeasureTheory Set
open scoped Topology ENNReal
set_option maxHeartbeats 1100000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (D : Dynamics E)

theorem small_preimage (v : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : tests E, D.average x = v ∧ ‖x.val‖ < ε := by
  obtain ⟨R,hR⟩ := exists_gt (‖v‖ / ε)
  have hr : 0 < R := lt_of_le_of_lt (by positivity) hR
  let S := Icc (0:ℝ) (R^2)
  have hs : MeasurableSet S := measurableSet_Icc
  have hf : volume S ≠ ⊤ := by rw [show S = Icc 0 (R^2) from rfl,Real.volume_Icc]; finiteness
  have hl : volume.real S = R^2 := by
    rw [measureReal_def,show S = Icc 0 (R^2) from rfl,Real.volume_Icc,sub_zero,
      ENNReal.toReal_ofReal (sq_nonneg _)]
  let c := (R^2)⁻¹ • v
  let y := indicatorConstLp 2 hs hf c
  let x : tests E := ⟨D.frame y,D.frame_mem (indicator_test hs hf c)⟩
  refine ⟨x,?_,?_⟩
  · change (∫ r : ℝ, D.frame.symm (D.frame y) r) = v
    rw [LinearIsometryEquiv.symm_apply_apply]
    have he : ⇑y =ᵐ[volume] S.indicator (fun _ => c) := indicatorConstLp_coeFn
    rw [integral_congr_ae he,integral_indicator hs,setIntegral_const,hl]
    exact smul_inv_smul₀ (by positivity : R^2 ≠ 0) v
  · change ‖D.frame y‖ < ε
    rw [LinearIsometryEquiv.norm_map]
    unfold y c
    rw [norm_indicatorConstLp (by norm_num) (by norm_num),hl,ENNReal.toReal_ofNat,
      ← Real.sqrt_eq_rpow,Real.sqrt_sq hr.le,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < (R^2)⁻¹)]
    have he : (R^2)⁻¹ * ‖v‖ * R = ‖v‖ / R := by field_simp
    rw [he,div_lt_iff₀ hr,mul_comm]
    exact (div_lt_iff₀ hε).mp hR

theorem fibre_dense (v : E) :
    Dense {x : Kin E | ∃ y : tests E, y.val = x ∧ D.average y = v} := by
  intro x
  refine closure_minimal ?_ isClosed_closure (tests_dense x)
  intro y hy
  let z : tests E := ⟨y,hy⟩
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨w,hw,hn⟩ := D.small_preimage (v - D.average z) hε
  refine ⟨(z+w).val,⟨z+w,rfl,?_⟩,?_⟩
  · rw [map_add,hw,add_sub_cancel]
  · change dist y (y+w.val) < ε
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
    exact hn

theorem graph_dense : DenseRange (fun x : tests E => (x.val,D.average x)) := by
  rintro ⟨x,v⟩
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨_,⟨y,rfl,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp (D.fibre_dense v x) ε hε
  exact ⟨_,⟨y,rfl⟩,by rw [Prod.dist_eq]; exact max_lt hy (by simpa using hε)⟩

theorem no_continuous_extension [Nontrivial E] (F : Kin E → E) (hf : Continuous F)
    (he : ∀ x : tests E, F x.val = D.average x) : False := by
  have hz : ∀ p : Kin E × E, F p.1 = p.2 :=
    fun p => D.graph_dense.induction_on p (isClosed_eq (hf.comp continuous_fst)
      continuous_snd) he
  obtain ⟨v,hv⟩ := exists_ne (0 : E)
  exact hv ((hz (0,v)).symm.trans (hz (0,0)))

#print axioms small_preimage
#print axioms fibre_dense
#print axioms graph_dense
#print axioms no_continuous_extension
end ADM.Gowdy.History.Dynamics
