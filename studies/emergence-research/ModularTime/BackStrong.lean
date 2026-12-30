import ModularTime.BackExperiment

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

variable {A : Detector H} {B : Detector K} {m : ℕ}

def Strong (A : Detector H) := ∀ x, Continuous (fun t => A.P t x)

theorem Detector.norm_le (A : Detector H) (s : ℝ) (x : H) : ‖A.P s x‖ ≤ ‖x‖ := by
  have h := norm_inner_le_norm (𝕜:=ℂ) x (A.P s x)
  have e : ⟪A.P s x,A.P s x⟫_ℂ = ⟪x,A.P s x⟫_ℂ := by rw [A.herm,A.project]
  rw [← e,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_norm] at h
  nlinarith [norm_nonneg x]

theorem Strong.joint (h : Strong A) {x : ℝ → H} {s : ℝ → ℝ}
    (hx : Continuous x) (hs : Continuous s) : Continuous (fun t => A.P (s t) (x t)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have z := tendsto_iff_norm_sub_tendsto_zero.mp (hx.tendsto u)
  have a : Tendsto (fun t => A.P (s t) (x t-x u)) (𝓝 u) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun t => A.norm_le (s t) (x t-x u)) z)
  have b := a.add (((h (x u)).comp hs).tendsto u)
  simp only [Function.comp_apply,map_sub,sub_add_cancel,zero_add] at b
  exact b

theorem Strong.run (h : Strong A) (r : Path) (x : ℝ → H)
    (hx : Continuous x) : Continuous (fun t => A.run (atTime r t) (x t)) := by
  induction r generalizing x with
  | nil => exact hx
  | cons y r ih =>
    exact ih _ (h.joint hx (s:=fun t => y.1 + t * (y.2-y.1))
      (continuous_const.add (continuous_id.mul continuous_const)))

theorem Strong.varies (h : Strong A) (m : ℕ) : Varies A.amp m := by
  intro r _
  exact continuous_const.inner (h.run r (fun _ => A.g) continuous_const)

end ModularTime.ReturnTest

