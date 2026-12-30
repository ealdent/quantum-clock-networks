import DeSitterFlowSignal
import GowdyFidelity

/-! # Finite overlap and clock ambiguity

The relative covariance comparison removes both phase rotations. The
state ray determines precisely the instantaneous signed product H a.
This distinguishes all times at fixed nonzero H without giving perfect
single-copy discrimination. -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter
open ADM.Gowdy.UV (Step)
open Real Filter
open scoped Topology
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 220000

open ADM.Gowdy
open scoped InnerProductSpace

private theorem left_rot (M : Step) (θ : ℝ) :
    ‖(comp (rot θ) M).beta‖^2 = ‖M.beta‖^2 := by
  rw [← Step.adj_beta_sq,comp_adj,rot_adjoint,beta_rot,Step.adj_beta_sq]

theorem relative_beta (v w θ φ : ℝ) :
    ‖(Fock.relative (comp (shear 1 v) (rot θ)) (comp (shear 1 w) (rot φ))).beta‖^2 =
      (v-w)^2*((v+w)^2+(v*w)^2)/4 := by
  have e (M N : Step) : Fock.relative M N = comp M.adj N := by
    simp only [Fock.relative,comp,Step.adj]
    congr 1 <;> ring
  rw [e,comp_adj,rot_adjoint,comp_assoc,left_rot,← comp_assoc,beta_rot,Step.beta_sq]
  simp only [comp,shear,Step.adj]
  ring

variable (e : Enumeration) (c s d t : ℝ)

def relative (i : ℕ) := Fock.relative (column e c s i) (column e d t i)

def loss := ∑' i, Fock.loss (relative e c s d t i)

theorem relative_value (i : ℕ) :
    let x := rate c s
    let y := rate d t
    let k := waveNumber e i
    ‖(relative e c s d t i).beta‖^2 =
      (x^2-y^2)^2 / (4*k^4) + (x-y)^2*(x*y)^2 / (4*k^6) := by
  dsimp only
  rw [relative,column,column,frame,frame,relative_beta,u,u,rate,rate]
  ring

theorem loss_sum : Summable (fun i => Fock.loss (relative e c s d t i)) :=
  Fock.loss_sum _ (Fock.relative_sum (column_det e c s) (column_det e d t)
    (prepare_covariant e c s) (prepare_covariant e d t))

theorem overlap : ‖⟪vacuum e c s,vacuum e d t⟫_ℂ‖ = Real.exp (-loss e c s d t) := by
  have he (i : ℕ) :
      ‖⟪plane e c s i Position.h.val,plane e d t i Position.h.val⟫_ℂ‖ =
        Real.exp (-Fock.loss (relative e c s d t i)) :=
    (Fock.relative_overlap _ _ (column_det e c s i) (column_det e d t i)).trans
      (Fock.log_weight _ (Fock.relative_det (column_det e c s i) (column_det e d t i)))
  have h := Product.overlap_exp (allowed e c s) (allowed e d t) _
    (loss_sum e c s d t).neg he
  rw [tsum_neg] at h
  exact h

theorem overlap_positive : 0 < ‖⟪vacuum e c s,vacuum e d t⟫_ℂ‖ :=
  (Real.exp_pos _).trans_eq (overlap e c s d t).symm

private theorem parallel_of_overlap (x y : Sector) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : ‖⟪x,y⟫_ℂ‖ = 1) : ∃ z : ℂ, ‖z‖ = 1 ∧ y = z • x := by
  refine ⟨⟪x,y⟫_ℂ,h,?_⟩
  have a : ‖⟪x,y⟫_ℂ • x - y‖^2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ),norm_smul,hx,hy,inner_smul_left,Complex.conj_mul',h]
    norm_num
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp a))).symm

theorem phase_iff :
    (∃ z : ℂ, ‖z‖ = 1 ∧ vacuum e d t = z • vacuum e c s) ↔ rate d t = rate c s := by
  constructor
  · rintro ⟨z,hz,he⟩
    exact phase_rate e c s hz he
  intro h
  apply parallel_of_overlap _ _ (unit e c s) (unit e d t)
  have a (i : ℕ) : Fock.loss (relative e c s d t i) = 0 := by
    rw [Fock.loss,relative_value,h]
    simp
  rw [overlap,loss]
  simp [a]

/-- Even on the completed product, no symmetric yes/no test can be
certainly true on one of these states and certainly false on another. -/
theorem no_perfect_test (A : Sector →ₗ[ℂ] Sector) (h : A.IsSymmetric)
    (h₁ : A (vacuum e c s) = vacuum e c s) (h₀ : A (vacuum e d t) = 0) : False := by
  have a := h (vacuum e c s) (vacuum e d t)
  rw [h₁,h₀,inner_zero_right] at a
  exact (overlap_positive e c s d t).ne' (by rw [a,norm_zero])

#print axioms relative_value
#print axioms loss_sum
#print axioms overlap
#print axioms overlap_positive
#print axioms phase_iff
#print axioms no_perfect_test

end ADM.Quantum.HJ.Flow.DeSitter
