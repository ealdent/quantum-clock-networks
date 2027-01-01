import LatticeChartFlowField
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall

/-! # Uniform local evolution, regularity and uniqueness for the chart

Use joint continuity to keep the whole family inside a specified germ.
Uniqueness only needs regularity on the reference solution.
-/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000

variable {S : Finset Site}

open Set
open scoped NNReal

/-- A common open time interval for an open set of starting points, with
any prescribed property valid near the central point. The parameter here
is elapsed time, measured from zero for every initial condition. -/
theorem local_ode_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → E} {x₀ : E} {P : E → Prop}
    (hf : ContDiffAt ℝ 1 F x₀) (hP : ∀ᶠ x in 𝓝 x₀, P x) :
    ∃ (ε : ℝ) (_ : 0 < ε) (U : Set E) (_ : IsOpen U) (_ : x₀ ∈ U)
      (Φ : E → ℝ → E) (L : ℝ≥0),
      (∀ x ∈ U, Φ x 0 = x) ∧
      (∀ x ∈ U, ∀ t ∈ Ioo (-ε) ε, HasDerivAt (Φ x) (F (Φ x t)) t ∧ P (Φ x t)) ∧
      (∀ t ∈ Ioo (-ε) ε, LipschitzOnWith L (fun x => Φ x t) U) ∧
      ContinuousOn (Function.uncurry Φ) (U ×ˢ Ioo (-ε) ε) := by
  obtain ⟨δ,hδ,a,r,B,K,hr,hpic⟩ := IsPicardLindelof.of_contDiffAt_one hf 0
  obtain ⟨Φ,hΦ,L,hL⟩ :=
    hpic.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  have hr' : 0 < (r : ℝ) := hr
  have hb : Metric.closedBall x₀ r ∈ 𝓝 x₀ := Metric.closedBall_mem_nhds x₀ hr'
  have hz : 0 ∈ Ioo (0-δ) (0+δ) := ⟨by linarith, by linarith⟩
  have hC : ContinuousOn (Function.uncurry Φ)
      (Metric.closedBall x₀ r ×ˢ Icc (0-δ) (0+δ)) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith _ L
      (fun x hx t ht => ((hΦ x hx).2 t ht).continuousWithinAt) hL
  have hT : Tendsto (Function.uncurry Φ) (𝓝 (x₀,0)) (𝓝 x₀) := by
    have hh := (hC.continuousAt (prod_mem_nhds hb (Icc_mem_nhds hz.1 hz.2))).tendsto
    have he : Function.uncurry Φ (x₀,0) = x₀ := (hΦ x₀ (mem_of_mem_nhds hb)).1
    rwa [he] at hh
  have hm : (Metric.closedBall x₀ r ×ˢ Ioo (0-δ) (0+δ)) ∩
      {z : E × ℝ | P (Φ z.1 z.2)} ∈ 𝓝 (x₀,0) :=
    inter_mem (prod_mem_nhds hb (Ioo_mem_nhds hz.1 hz.2)) (hT.eventually hP)
  rw [nhds_prod_eq] at hm
  obtain ⟨A,hA,J,hJ,hsub⟩ := Filter.mem_prod_iff.mp hm
  obtain ⟨U,hU,ho,h₀⟩ := mem_nhds_iff.mp hA
  obtain ⟨ε,hε,hεJ⟩ := Metric.mem_nhds_iff.mp hJ
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hεJ
  have h₁ : U ⊆ Metric.closedBall x₀ r :=
    fun _ hx => (hsub (mk_mem_prod (hU hx) (mem_of_mem_nhds hJ))).1.1
  have h₂ : Ioo (-ε) ε ⊆ Ioo (0-δ) (0+δ) :=
    fun _ ht => (hsub (mk_mem_prod (hU h₀) (hεJ ht))).1.2
  have h₃ := h₂.trans Ioo_subset_Icc_self
  refine ⟨ε,hε,U,ho,h₀,Φ,L,fun x hx => (hΦ x (h₁ hx)).1,?_,
    fun t ht => (hL t (h₃ ht)).mono h₁, hC.mono (prod_mono h₁ h₃)⟩
  intro x hx t ht
  exact ⟨((hΦ x (h₁ hx)).2 t (h₃ ht)).hasDerivAt (Icc_mem_nhds (h₂ ht).1 (h₂ ht).2),
    (hsub (mk_mem_prod (hU hx) (hεJ ht))).2⟩

variable {κ : ℝ} {H : Input S → ℝ} {γ η : ℝ → Input S} {U : Set ℝ} {s : ℝ}

/-- Two solutions with the same datum agree as germs. The competitor
is only required to obey the equations near the meeting time. -/
theorem canonical_germ_unique (hH : ContDiffAt ℝ ∞ H (γ s))
    (hγ : ∀ᶠ t in 𝓝 s, HasDerivAt γ (canonicalField κ H (γ t)) t)
    (hη : ∀ᶠ t in 𝓝 s, HasDerivAt η (canonicalField κ H (η t)) t)
    (he : γ s = η s) : γ =ᶠ[𝓝 s] η := by
  have hC : ContDiffAt ℝ 1 (canonicalField κ H) (γ s) :=
    (canonicalField_smooth κ hH).of_le (by simp)
  obtain ⟨K,W,hW,hL⟩ := hC.exists_lipschitzOnWith
  refine ODE_solution_unique_of_eventually (v := fun _ => canonicalField κ H)
    (s := fun _ => W) (Eventually.of_forall fun _ => hL) (hγ.and ?_) (hη.and ?_) he
  · exact hγ.self_of_nhds.continuousAt.preimage_mem_nhds hW
  · rw [he] at hW
    exact hη.self_of_nhds.continuousAt.preimage_mem_nhds hW

/-- Propagate germ uniqueness through the entire connected overlap.
No regularity of H away from the reference curve is required. -/
theorem canonical_unique (ho : IsOpen U) (hc : IsPreconnected U)
    (hH : ∀ t ∈ U, ContDiffAt ℝ ∞ H (γ t))
    (hγ : ∀ t ∈ U, HasDerivAt γ (canonicalField κ H (γ t)) t)
    (hη : ∀ t ∈ U, HasDerivAt η (canonicalField κ H (η t)) t)
    (hs : s ∈ U) (he : γ s = η s) : EqOn γ η U := by
  have hloc (x : ℝ) (hx : x ∈ U) : ∀ᶠ y in 𝓝[U] x, γ x = η x ↔ γ y = η y := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    by_cases h : γ x = η x
    · have hm := eventually_mem_set.mpr (ho.mem_nhds hx)
      have eq := canonical_germ_unique (hH x hx) (hm.mono hγ) (hm.mono hη) h
      exact eq.mono fun _ hy => iff_of_true h hy
    · have hne := ((hγ x hx).continuousAt.sub (hη x hx).continuousAt).eventually_ne
        (sub_ne_zero.mpr h)
      exact hne.mono fun _ hy => iff_of_false h (sub_ne_zero.mp hy)
  intro t ht
  exact (hc.induction₂ (fun x y => γ x = η x ↔ γ y = η y) hloc
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) hs ht).mp he

/-- Bootstrap the derivative equation to smoothness in the time variable. -/
theorem canonical_smooth (ho : IsOpen U)
    (hH : ∀ t ∈ U, ContDiffAt ℝ ∞ H (γ t))
    (hγ : ∀ t ∈ U, HasDerivAt γ (canonicalField κ H (γ t)) t) :
    ContDiffOn ℝ ∞ γ U := by
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun t ht => (hγ t ht).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen ho]
    refine ⟨fun t ht => (hγ t ht).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    refine ContDiffOn.congr (f := canonicalField κ H ∘ γ) ?_ (fun t ht => (hγ t ht).deriv)
    intro t ht
    exact (contDiffAt_infty.mp (canonicalField_smooth κ (hH t ht)) n).comp_contDiffWithinAt
      t (ih t ht)

#print axioms local_ode_family
#print axioms canonical_germ_unique
#print axioms canonical_unique
#print axioms canonical_smooth
end ADM.Quantum.LatticeChart
