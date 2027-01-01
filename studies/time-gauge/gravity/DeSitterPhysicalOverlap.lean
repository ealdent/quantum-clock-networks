import DeSitterPhysicalSignal

/-! # Positive physical overlap, with exactly the original tensor multiplicity -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096


variable (e : Catalog) (c s d t : ℝ)

def relative (i : ℕ) := Fock.relative (column e c s i) (column e d t i)

def loss := ∑' i, Fock.loss (relative e c s d t i)

theorem loss_sum : Summable (fun i => Fock.loss (relative e c s d t i)) :=
  (DeSitter.loss_sum enumeration c s d t).comp_injective (single_injective e)

theorem relative_value (i : ℕ) :
    let x := rate c s
    let y := rate d t
    let a := k e i
    ‖(relative e c s d t i).beta‖^2 =
      (x^2-y^2)^2 / (4*a^4) + (x-y)^2*(x*y)^2 / (4*a^6) := by
  have h := DeSitter.relative_value enumeration c s d t (single e i)
  rw [single_freq] at h
  exact h

theorem count (f : Enumeration) : DeSitter.loss f c s d t = 2 * loss e c s d t := by
  let g := (reindex e).trans f.symm
  let F := fun i => Fock.loss (DeSitter.relative f c s d t i)
  have hs : Summable (fun z => F (g z)) := g.summable_iff.mpr (DeSitter.loss_sum f c s d t)
  have h (i : ℕ) (b : Fin 2) : F (g (i,b)) = Fock.loss (relative e c s d t i) := by
    simp only [F,DeSitter.relative,DeSitter.column,waveNumber,g,Equiv.trans_apply,
      Equiv.apply_symm_apply,reindex_freq,relative,column_eq]
  change (∑' i, F i) = _
  rw [← g.tsum_eq,hs.tsum_prod,loss,← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [tsum_fintype,Fin.sum_univ_two,h,h,two_mul]

theorem overlap : ‖⟪state e c s,state e d t⟫_ℂ‖ = Real.exp (-2 * loss e c s d t) := by
  have he (i : ℕ) :
      ‖⟪two e c s i Position₂.h.val,two e d t i Position₂.h.val⟫_ℂ‖ =
        Real.exp (-2 * Fock.loss (relative e c s d t i)) := by
    have hh : ‖⟪one e c s i Weyl.vacuum,one e d t i Weyl.vacuum⟫_ℂ‖ =
        Real.exp (-Fock.loss (relative e c s d t i)) :=
      (Fock.relative_overlap _ _ (column_det e c s i) (column_det e d t i)).trans
        (Fock.log_weight _ (Fock.relative_det (column_det e c s i) (column_det e d t i)))
    change ‖⟪two e c s i Weyl.vacuum₂,two e d t i Weyl.vacuum₂⟫_ℂ‖ = _
    rw [two,two,Weyl.vacuum₂,Weyl.pair_ket₂,Weyl.pair_ket₂,Weyl.inner_ket₂,
      norm_mul,hh,← Real.exp_add]
    congr 1
    ring
  have hi := Product.overlap_exp (allowed e c s) (allowed e d t) _
    ((loss_sum e c s d t).mul_left (-2)) he
  rw [tsum_mul_left] at hi
  exact hi

theorem unchanged (f : Enumeration) :
    ‖⟪state e c s,state e d t⟫_ℂ‖ = ‖⟪vacuum f c s,vacuum f d t⟫_ℂ‖ := by
  rw [overlap,DeSitter.overlap,count e,neg_mul]

theorem overlap_positive : 0 < ‖⟪state e c s,state e d t⟫_ℂ‖ :=
  (Real.exp_pos _).trans_eq (overlap e c s d t).symm

theorem parallel (h : ‖⟪state e c s,state e d t⟫_ℂ‖ = 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ state e d t = z • state e c s := by
  refine ⟨⟪state e c s,state e d t⟫_ℂ,h,?_⟩
  have a : ‖⟪state e c s,state e d t⟫_ℂ • state e c s - state e d t‖^2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ),norm_smul,unit,unit,inner_smul_left,Complex.conj_mul',h]
    norm_num
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp a))).symm

theorem phase_iff :
    (∃ z : ℂ, ‖z‖ = 1 ∧ state e d t = z • state e c s) ↔ rate d t = rate c s := by
  constructor
  · rintro ⟨z,hz,he⟩
    exact phase_rate e c s hz he
  intro h
  apply parallel e c s d t
  have a (i : ℕ) : Fock.loss (relative e c s d t i) = 0 := by
    rw [Fock.loss,relative_value,h]
    simp
  rw [overlap,loss]
  simp [a]

theorem no_return (hc : c ≠ 0) (hs : s ≠ t) :
    ¬ ∃ z : ℂ, ‖z‖ = 1 ∧ state e c t = z • state e c s := by
  rw [phase_iff,rate,rate]
  have h : hubble c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) (by norm_num)
  exact fun he => rates_separate hc (Ne.symm hs) (mul_left_cancel₀ h he)

#print axioms relative_value
#print axioms count
#print axioms overlap
#print axioms unchanged
#print axioms overlap_positive
#print axioms phase_iff
#print axioms no_return

end ADM.Quantum.HJ.Flow.DeSitter.Torus
