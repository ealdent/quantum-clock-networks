import BargmannBase

/-! # Derivatives of germs with quantitative smoothness bounds -/
noncomputable section
namespace ADM.Quantum.Bargmann
open Filter Set
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 120000

variable {ι : Type}

variable [Fintype ι] [DecidableEq ι]
variable {x : Phase ι} {f g : Phase ι → ℂ}

theorem D_congr (l : Label ι) (h : f =ᶠ[𝓝 x] g) : D l f =ᶠ[𝓝 x] D l g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  rw [D,D,hy]

theorem jet_congr (w : List (Label ι)) (h : f =ᶠ[𝓝 x] g) :
    jet w f =ᶠ[𝓝 x] jet w g := by
  induction w with
  | nil => exact h
  | cons l w ih => exact D_congr l ih

theorem jet_congr_at (w : List (Label ι)) (h : f =ᶠ[𝓝 x] g) : jet w f x = jet w g x :=
  (jet_congr w h).eq_of_nhds

theorem D_regular (l : Label ι) (m : ℕ) (h : ContDiffAt ℝ (↑(m+1:ℕ)) f x) :
    ContDiffAt ℝ m (D l f) x := by
  have hd : ContDiffAt ℝ m (fderiv ℝ f) x := h.fderiv_right (by simp)
  exact ((hd.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (hd.clm_apply contDiffAt_const))).div_const _

theorem jet_regular (w : List (Label ι)) (m : ℕ)
    (h : ContDiffAt ℝ (↑(w.length+m:ℕ)) f x) : ContDiffAt ℝ m (jet w f) x := by
  induction w generalizing m with
  | nil =>
    rw [List.length_nil,Nat.zero_add] at h
    exact h
  | cons l w ih =>
    rw [List.length_cons,Nat.add_right_comm,Nat.add_assoc] at h
    exact D_regular l m (ih (m+1) h)

theorem D_smooth (l : Label ι) (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (D l f) x :=
  contDiffAt_infty.mpr fun n => D_regular l n (contDiffAt_infty.mp h _)

theorem jet_smooth (w : List (Label ι)) (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (jet w f) x :=
  contDiffAt_infty.mpr fun n => jet_regular w n (contDiffAt_infty.mp h _)

theorem jet_deriv (w : List (Label ι)) (h : ContDiffAt ℝ (↑(w.length+1:ℕ)) f x) :
    DifferentiableAt ℝ (jet w f) x := (jet_regular w 1 h).differentiableAt (by simp)

theorem jet_append (v w : List (Label ι)) (f : Phase ι → ℂ) :
    jet (v ++ w) f = jet v (jet w f) := by
  induction v with
  | nil => rfl
  | cons l v ih => simp only [List.cons_append,jet_cons,ih]

#print axioms jet_congr
#print axioms jet_regular
#print axioms jet_smooth
end ADM.Quantum.Bargmann
