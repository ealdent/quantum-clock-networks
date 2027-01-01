import ScalarWardOutputs

/-!
# The cost of retaining a longer word, or a shift on it

Transport a *whole* outer word by symmetry before taking the limit.
This applies if only a lower-depth Ward test is available.
-/
noncomputable section
namespace ADM.Quantum.ScalarWard
open JetWard.Regulated TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1650000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]

variable {A : Scheme E} {v z : ∀ n, E n} {P Q : OpNet E}

def Dual (P Q : OpNet E) : Prop := ∀ n x y, ⟪x,P n y⟫_ℝ = ⟪Q n x,y⟫_ℝ

theorem dual_raw (A : Scheme E) (w : List R) : Dual (raw A w) (raw A w.reverse) :=
  raw_adj A w

theorem dual_bracket (A : Scheme E) (f g : R) (w : List R) :
    Dual (JetWard.Regulated.comm (normal A f) (normal A g) * raw A w)
      (-(raw A w.reverse * JetWard.Regulated.comm (normal A f) (normal A g))) := by
  intro n x y
  change ⟪x,(A n).bracket f g (raw A w n y)⟫_ℝ =
    ⟪-raw A w.reverse n ((A n).bracket f g x),y⟫_ℝ
  rw [Stage.skew,← real_inner_comm (raw A w n y),raw_adj,inner_neg_left]

namespace Dual
variable (h : Dual P Q)
include h

theorem bound (n : ℕ) (y : E n) :
    ‖P n y‖^2 ≤ ‖Q n (P n y)‖ * ‖y‖ := by
  rw [← real_inner_self_eq_norm_sq,h n]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

theorem vanish (hv : Fades v) (hq : Capped (fun n => Q n (P n (v n)))) :
    Fades (fun n => P n (v n)) := by
  apply Fades.of_sq
  have ht := hq.inner_zero hv
  apply ht.congr'
  filter_upwards with n
  rw [h n,real_inner_comm]

theorem cost (hv : Fades v) (he : Fades (fun n => z n - P n (v n)))
    {γ η : ℝ} (hη : 0 < η) (hγ : η < γ) (hz : ∀ᶠ n in atTop, γ ≤ ‖z n‖) :
    (∀ᶠ n in atTop, γ * (γ-η) ≤ ‖Q n (z n)‖ * ‖v n‖) ∧
      Tendsto (fun n => ‖Q n (z n)‖) atTop atTop := by
  unfold Fades at he hv
  have hh : ∀ᶠ n in atTop, γ * (γ-η) ≤ ‖Q n (z n)‖ * ‖v n‖ := by
    filter_upwards [hz,he.eventually (gt_mem_nhds hη)] with n hn hn'
    have ha := (le_abs_self _).trans (abs_real_inner_le_norm (z n) (z n - P n (v n)))
    rw [inner_sub_right,real_inner_self_eq_norm_sq,h n] at ha
    have hb := (le_abs_self _).trans (abs_real_inner_le_norm (Q n (z n)) (v n))
    have hc := mul_le_mul hn (sub_le_sub hn hn'.le) (sub_nonneg.mpr hγ.le) (norm_nonneg _)
    nlinarith only [ha,hb,hc]
  refine ⟨hh,tendsto_atTop.2 fun r => ?_⟩
  have ht := hv.const_mul r
  rw [mul_zero] at ht
  have hp := mul_pos (hη.trans hγ) (sub_pos.mpr hγ)
  filter_upwards [hh,ht.eventually (gt_mem_nhds hp)] with n hlo hhi
  exact (lt_of_mul_lt_mul_right (hhi.trans_le hlo) (norm_nonneg _)).le

end Dual

/-- If the one-normal Gram test holds, a nonzero one-excitation shift
forces a five-normal blowup, without any higher Ward assumption. -/
theorem signal_cost (hs : Diag₁ (one A)) (f g u : R)
    {γ : ℝ} (hγ : 0 < γ) (hz : ∀ᶠ n in atTop, γ ≤ ‖(A n).signal f g u‖) :
    Tendsto (fun n => ‖(A n).bracket f g ((A n).signal f g u)‖) atTop atTop := by
  have he := ((dual_bracket A f g []).cost (seed hs u)
    (z:=fun n => (A n).signal f g u) (by
      change Fades (fun n => (A n).signal f g u - (A n).signal f g u)
      simp [Fades]) (half_pos hγ) (half_lt_self hγ) hz).2
  change Tendsto (fun n => ‖-(A n).bracket f g ((A n).signal f g u)‖) _ _ at he
  simpa only [norm_neg] using he

/-- Thus a surviving four-normal output, even with the depth-three mixed
tests, forces divergence in the next degree on a specified word. -/
theorem fourth_cost (hs : Weak A 3) (f g h u : R)
    {γ : ℝ} (hγ : 0 < γ)
    (hz : ∀ᶠ n in atTop, γ ≤ ‖(A n).word [f,g,h,u]‖) :
    Tendsto (fun n => ‖(A n).word [f,f,g,h,u]‖) atTop atTop :=
  ((dual_raw A [f]).cost (hs.triple g h u)
    (z:=fun n => (A n).word [f,g,h,u]) (by
      change Fades (fun n => (A n).word [f,g,h,u] - (A n).word [f,g,h,u])
      simp [Fades]) (half_pos hγ) (half_lt_self hγ) hz).2

#print axioms Dual.cost
#print axioms signal_cost
#print axioms fourth_cost
end ADM.Quantum.ScalarWard
