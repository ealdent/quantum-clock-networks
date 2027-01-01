import NormalWeakMetric

/-! # Only three normal graph vectors are needed for the weak contradiction -/
noncomputable section
namespace ADM.Quantum.NormalField.Weak
open TorusSpace Wheeler HJ Weight Shear MeasureTheory Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 210000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Real probes G of one configuration variable. The norm condition is
the ordinary spectral multiplier bound applied to x and to F x. -/
def Multiplies (G : ℕ → Q → ℝ) (u : E) (U : ℕ → E) : Prop :=
  ∀ j, ∀ r : ℝ, (∀ z, |G j z| ≤ r) → ‖U j‖ ≤ r * ‖u‖

/-- For Hx=h and H(Fx)=k this is the negative of the weak form of
[[H,F],G]. No H(Gx) or F(Hx) appears. -/
def mixed (h k g fg : E) := 2 * (⟪k,g⟫_ℂ - ⟪h,fg⟫_ℂ).re

theorem mixed_le (h k g fg : E) : mixed h k g fg ≤ 2*(‖k‖*‖g‖+‖h‖*‖fg‖) := by
  unfold mixed
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans
    (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)))

theorem graph_estimate {G : ℕ → Q → ℝ} {x f : E} (h k : E) {g fg : ℕ → E}
    (a : Multiplies G x g) (b : Multiplies G f fg)
    (hc : ∀ j z, |G j z| ≤ small j) (j : ℕ) :
    mixed h k (g j) (fg j) ≤ (2*(‖k‖*‖x‖ + ‖h‖*‖f‖)) * small j := by
  refine (mixed_le _ _ _ _).trans ?_
  have e := mul_le_mul_of_nonneg_left (a j _ (hc j)) (norm_nonneg k)
  have d := mul_le_mul_of_nonneg_left (b j _ (hc j)) (norm_nonneg h)
  linarith only [e,d]

theorem ba (j : ℕ) (z : Q) : |readA j z| ≤ small j := a_bound _ _
theorem bb (j : ℕ) (z : Q) : |readB j z| ≤ small j := b_bound _ _

attribute [local instance] VolumeLaw.cylinders

variable (μ : Measure Q) [IsProbabilityMeasure μ]

theorem no_graph (x h f k u l : E) (g fg r ur : ℕ → E)
    (hg : Multiplies readA x g) (hfg : Multiplies readA f fg)
    (hr : Multiplies readB x r) (hur : Multiplies readB u ur)
    (A : ∀ j, (∫ z, targetA j z ∂μ) = mixed h k (g j) (fg j))
    (B : ∀ j, (∫ z, targetB j z ∂μ) = mixed h l (r j) (ur j)) : False := by
  apply no_response μ (2*(‖k‖*‖x‖ + ‖h‖*‖f‖) + 2*(‖l‖*‖x‖ + ‖h‖*‖u‖))
  intro j
  rw [A,B,add_mul]
  exact add_le_add (graph_estimate h k hg hfg ba j) (graph_estimate h l hr hur bb j)


/-- A phase W=e^(iF) needs the vector d=W*H(Wx)−Hx. -/
def jump (d g : E) := -2 * (⟪d,g⟫_ℂ).im

theorem jump_estimate {G : ℕ → Q → ℝ} {x : E} (d : E) {g : ℕ → E}
    (a : Multiplies G x g) (hc : ∀ j z, |G j z| ≤ small j) (j : ℕ) :
    jump d (g j) ≤ (2*‖d‖*‖x‖) * small j := by
  have e := (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans
    (norm_inner_le_norm d (g j)))
  have t := mul_le_mul_of_nonneg_left (a j _ (hc j)) (norm_nonneg d)
  unfold jump
  linarith only [e,t]

theorem no_phases (x d e : E) (g r : ℕ → E)
    (hg : Multiplies readA x g) (hr : Multiplies readB x r)
    (A : ∀ j, (∫ z, targetA j z ∂μ) = jump d (g j))
    (B : ∀ j, (∫ z, targetB j z ∂μ) = jump e (r j)) : False := by
  apply no_response μ (2*‖d‖*‖x‖ + 2*‖e‖*‖x‖)
  intro j
  rw [A,B,add_mul]
  exact add_le_add (jump_estimate d hg ba j) (jump_estimate e hr bb j)

#print axioms mixed_le
#print axioms graph_estimate
#print axioms ba
#print axioms bb
#print axioms no_graph
#print axioms jump_estimate
#print axioms no_phases
end ADM.Quantum.NormalField.Weak
