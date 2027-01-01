import LatticeChartFlowNoether
import LatticeChartFlowODE

/-! # Local canonical flow preserving the residual ADM charges

The chart is parameterized by absolute log scale. The property P records
any desired local conclusion about the reconstructed nonlinear data.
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

/-- The path is only specified on the indicated open interval. -/
structure CanonicalEvolution (κ : ℝ) (H : Input S → ℝ) (P : Input S → Prop)
    (d : Input S) (ε : ℝ) (γ : ℝ → Input S) : Prop where
  positive : 0 < ε
  initial : γ d.1 = d
  ode : ∀ t ∈ Ioo (d.1-ε) (d.1+ε), HasDerivAt γ (canonicalField κ H (γ t)) t
  regular : ∀ t ∈ Ioo (d.1-ε) (d.1+ε), ContDiffAt ℝ ∞ H (γ t)
  admissible : ∀ t ∈ Ioo (d.1-ε) (d.1+ε), P (γ t)
  conserved : ∀ t ∈ Ioo (d.1-ε) (d.1+ε), moment (γ t) = moment d

variable {κ : ℝ} {H : Input S → ℝ} {P : Input S → Prop}
  {d d₀ : Input S} {γ : ℝ → Input S} {ε : ℝ}

namespace CanonicalEvolution

variable (e : CanonicalEvolution κ H P d ε γ)
include e

theorem start_mem : d.1 ∈ Ioo (d.1-ε) (d.1+ε) :=
  ⟨sub_lt_self _ e.positive, lt_add_of_pos_right _ e.positive⟩

theorem scale (t : ℝ) (ht : t ∈ Ioo (d.1-ε) (d.1+ε)) : (γ t).1 = t := by
  have h (r : ℝ) (hr : r ∈ Ioo (d.1-ε) (d.1+ε)) :=
    (canonicalField_iff.mp (e.ode r hr)).1
  exact isOpen_Ioo.eqOn_of_deriv_eq (g := fun r : ℝ => r) isPreconnected_Ioo
    (fun r hr => (h r hr).differentiableAt.differentiableWithinAt) differentiableOn_id
    (fun r hr => (h r hr).deriv.trans (hasDerivAt_id' r).deriv.symm)
    e.start_mem (congrArg Prod.fst e.initial) ht

theorem smooth : ContDiffOn ℝ ∞ γ (Ioo (d.1-ε) (d.1+ε)) :=
  canonical_smooth isOpen_Ioo e.regular e.ode

theorem equations (t : ℝ) (ht : t ∈ Ioo (d.1-ε) (d.1+ε)) (i : ↥S) (b : Fin 2) :
    HasDerivAt (fun r => (γ r).2.1 i b) (κ * pPartial H (γ t) i b) t ∧
    HasDerivAt (fun r => (γ r).2.2 i b) (-(κ * xPartial H (γ t) i b)) t :=
  let h := canonicalField_iff.mp (e.ode t ht)
  ⟨h.2.1 i b, h.2.2 i b⟩

theorem unique {η : ℝ → Input S} (h₀ : η d.1 = d)
    (hη : ∀ t ∈ Ioo (d.1-ε) (d.1+ε), HasDerivAt η (canonicalField κ H (η t)) t) :
    EqOn γ η (Ioo (d.1-ε) (d.1+ε)) :=
  canonical_unique isOpen_Ioo isPreconnected_Ioo e.regular e.ode hη e.start_mem
    (e.initial.trans h₀.symm)

theorem germ_unique {η : ℝ → Input S} (h₀ : η d.1 = d)
    (hη : ∀ᶠ t in 𝓝 d.1, HasDerivAt η (canonicalField κ H (η t)) t) :
    γ =ᶠ[𝓝 d.1] η :=
  canonical_germ_unique (e.regular _ e.start_mem)
    ((eventually_mem_set.mpr (isOpen_Ioo.mem_nhds e.start_mem)).mono e.ode)
    hη (e.initial.trans h₀.symm)

/-- Restart at an intermediate datum. The old and new evolutions agree
on their full common time interval, which may extend in both directions. -/
theorem restart {d' : Input S} {P' : Input S → Prop} {δ : ℝ} {η : ℝ → Input S}
    (e' : CanonicalEvolution κ H P' d' δ η) {t : ℝ}
    (ht : t ∈ Ioo (d.1-ε) (d.1+ε)) (hm : γ t = d') :
    EqOn γ η (Ioo (d.1-ε) (d.1+ε) ∩ Ioo (d'.1-δ) (d'.1+δ)) := by
  have hclock : d'.1 = t := (congrArg Prod.fst hm).symm.trans (e.scale t ht)
  have hs : d'.1 ∈ Ioo (d.1-ε) (d.1+ε) := hclock.symm ▸ ht
  refine canonical_unique (isOpen_Ioo.inter isOpen_Ioo)
    ((convex_Ioo (𝕜 := ℝ) _ _).inter (convex_Ioo _ _)).isPreconnected
    (fun r hr => e.regular r hr.1) (fun r hr => e.ode r hr.1)
    (fun r hr => e'.ode r hr.2) ⟨hs, e'.start_mem⟩ ?_
  exact (congrArg γ hclock).trans (hm.trans e'.initial.symm)

theorem neutral (hd : moment d = 0) (t : ℝ) (ht : t ∈ Ioo (d.1-ε) (d.1+ε)) :
    moment (γ t) = 0 :=
  (e.conserved t ht).trans hd

end CanonicalEvolution

/-- Convert log length back to the homogeneous reference parameter τ.
This checks the normalization without asserting a lapse for perturbed data. -/
theorem CanonicalEvolution.background_equations {c : ℝ}
    (e : CanonicalEvolution (-4/c) H P d ε γ) (hc : c ≠ 0)
    (τ : ℝ) (ht : d.1 + HJ.Flow.hubble c * τ ∈ Ioo (d.1-ε) (d.1+ε))
    (i : ↥S) (b : Fin 2) :
    HasDerivAt (fun r => (γ (d.1 + HJ.Flow.hubble c * r)).2.1 i b)
      (pPartial H (γ (d.1 + HJ.Flow.hubble c * τ)) i b) τ ∧
    HasDerivAt (fun r => (γ (d.1 + HJ.Flow.hubble c * r)).2.2 i b)
      (-xPartial H (γ (d.1 + HJ.Flow.hubble c * τ)) i b) τ := by
  obtain ⟨hx,hp⟩ := e.equations _ ht i b
  have h : HasDerivAt (fun r => d.1 + HJ.Flow.hubble c * r) (HJ.Flow.hubble c) τ := by
    simpa using ((hasDerivAt_id' τ).const_mul (HJ.Flow.hubble c)).const_add d.1
  have he (a : ℝ) : (-4/c * a) * HJ.Flow.hubble c = a := by
    rw [HJ.Flow.hubble]
    field_simp
  exact ⟨by simpa only [he] using hx.comp τ h,
    by simpa only [neg_mul, he] using hp.comp τ h⟩

/-- The full family has a uniform lifespan, joint continuity on its
open domain and a uniform Lipschitz bound at equal elapsed log scale. -/
theorem exists_continuous_canonicalFlow (κ : ℝ)
    (hH : ∀ᶠ x in 𝓝 d₀, ContDiffAt ℝ ∞ H x)
    (hi : ∀ᶠ x in 𝓝 d₀, ∀ᶠ u in 𝓝 (0 : Point), H (action u x) = H x)
    (hP : ∀ᶠ x in 𝓝 d₀, P x) :
    ∃ (ε : ℝ) (_ : 0 < ε) (U : Set (Input S)) (_ : IsOpen U) (_ : d₀ ∈ U)
      (Φ : Input S → ℝ → Input S) (L : ℝ≥0),
      (∀ d ∈ U, CanonicalEvolution κ H P d ε (Φ d)) ∧
      (∀ τ ∈ Ioo (-ε) ε, LipschitzOnWith L (fun d => Φ d (d.1+τ)) U) ∧
      ContinuousOn (Function.uncurry Φ)
        {z : Input S × ℝ | z.1 ∈ U ∧ z.2 ∈ Ioo (z.1.1-ε) (z.1.1+ε)} := by
  have hF : ContDiffAt ℝ 1 (canonicalField κ H) d₀ :=
    (canonicalField_smooth κ hH.self_of_nhds).of_le (by simp)
  obtain ⟨ε,hε,U,ho,h₀,α,L,hα,hsol,hL,hC⟩ := local_ode_family hF (hH.and (hi.and hP))
  let Φ (d : Input S) (t : ℝ) := α d (t-d.1)
  have htime (a t : ℝ) (ht : t ∈ Ioo (a-ε) (a+ε)) : t-a ∈ Ioo (-ε) ε :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨ε,hε,U,ho,h₀,Φ,L,?_,?_,?_⟩
  · intro d hd
    have hstart : Φ d d.1 = d := by simp [Φ, hα d hd]
    have h (t : ℝ) (ht : t ∈ Ioo (d.1-ε) (d.1+ε)) :=
      hsol d hd (t-d.1) (htime d.1 t ht)
    have hode (t : ℝ) (ht : t ∈ Ioo (d.1-ε) (d.1+ε)) :
        HasDerivAt (Φ d) (canonicalField κ H (Φ d t)) t :=
      (h t ht).1.comp_sub_const t d.1
    refine ⟨hε, hstart, hode, fun t ht => (h t ht).2.1,
      fun t ht => (h t ht).2.2.2, ?_⟩
    intro t ht
    have hs : d.1 ∈ Ioo (d.1-ε) (d.1+ε) :=
      ⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩
    exact (moment_conserved isOpen_Ioo isPreconnected_Ioo hode
      (fun r hr => (h r hr).2.1.differentiableAt (by simp))
      (fun r hr => (h r hr).2.2.1) ht hs).trans (congrArg moment hstart)
  · intro τ hτ
    simpa only [Φ, add_sub_cancel_left] using hL τ hτ
  · have hmap : Continuous (fun z : Input S × ℝ => (z.1, z.2-z.1.1)) :=
      continuous_fst.prodMk (continuous_snd.sub continuous_fst.fst)
    exact hC.comp hmap.continuousOn (fun z hz => ⟨hz.1, htime _ _ hz.2⟩)

/-- Every nearby datum has a smooth, locally unique canonical evolution
preserving all three moment coordinates and remaining in the chart. -/
theorem exists_canonicalFlow (κ : ℝ)
    (hH : ∀ᶠ x in 𝓝 d₀, ContDiffAt ℝ ∞ H x)
    (hi : ∀ᶠ x in 𝓝 d₀, ∀ᶠ u in 𝓝 (0 : Point), H (action u x) = H x)
    (hP : ∀ᶠ x in 𝓝 d₀, P x) :
    ∃ ε > (0 : ℝ), ∀ᶠ d in 𝓝 d₀, ∃ γ : ℝ → Input S, CanonicalEvolution κ H P d ε γ := by
  obtain ⟨ε,hε,U,ho,h₀,Φ,_,hΦ,_⟩ := exists_continuous_canonicalFlow κ hH hi hP
  refine ⟨ε,hε,?_⟩
  filter_upwards [ho.mem_nhds h₀] with d hd
  exact ⟨Φ d, hΦ d hd⟩

/-- Apply a local reconstruction theorem that needs zero residual charge.
For neutral initial data the reconstructed property then holds at every time. -/
theorem exists_neutral_canonicalFlow (κ : ℝ)
    (hH : ∀ᶠ x in 𝓝 d₀, ContDiffAt ℝ ∞ H x)
    (hi : ∀ᶠ x in 𝓝 d₀, ∀ᶠ u in 𝓝 (0 : Point), H (action u x) = H x)
    (hP : ∀ᶠ x in 𝓝 d₀, moment x = 0 → P x) :
    ∃ ε > (0 : ℝ), ∀ᶠ d in 𝓝 d₀, moment d = 0 →
      ∃ γ : ℝ → Input S, CanonicalEvolution κ H P d ε γ := by
  obtain ⟨ε,hε,h⟩ := exists_canonicalFlow κ hH hi hP
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with d hd
  intro hneutral
  obtain ⟨γ,e⟩ := hd
  exact ⟨γ,e.positive,e.initial,e.ode,e.regular,
    fun t ht => e.admissible t ht (e.neutral hneutral t ht), e.conserved⟩

/-- The frozen nonlinear Hamiltonian, with its full non-TT correction.
A neutral-to-vacuum reconstruction at nearby inputs suffices to obtain
the exact pointwise and smeared constraints throughout each neutral path. -/
theorem exists_vacuum_canonicalFlow (κ : ℝ) {c : ℝ} {Z : Input S → Tensor R}
    {z : Input S → Q} {w : Input S → State R}
    (hH : ∀ᶠ x in 𝓝 d₀, ContDiffAt ℝ ∞ (fun d => ham c d (Z d)) x)
    (hi : ∀ᶠ x in 𝓝 d₀, ∀ᶠ u in 𝓝 (0 : Point),
      ham c (action u x) (Z (action u x)) = ham c x (Z x))
    (hv : ∀ᶠ x in 𝓝 d₀, moment x = 0 → LatticeExact.Vacuum c (z x) (w x)) :
    ∃ ε > (0 : ℝ), ∀ᶠ d in 𝓝 d₀, moment d = 0 →
      ∃ γ : ℝ → Input S, CanonicalEvolution κ (fun x => ham c x (Z x))
        (fun x => LatticeExact.Vacuum c (z x) (w x)) d ε γ :=
  exists_neutral_canonicalFlow κ hH hi hv

#print axioms CanonicalEvolution.start_mem
#print axioms CanonicalEvolution.scale
#print axioms CanonicalEvolution.smooth
#print axioms CanonicalEvolution.equations
#print axioms CanonicalEvolution.unique
#print axioms CanonicalEvolution.germ_unique
#print axioms CanonicalEvolution.restart
#print axioms CanonicalEvolution.neutral
#print axioms CanonicalEvolution.background_equations
#print axioms exists_continuous_canonicalFlow
#print axioms exists_canonicalFlow
#print axioms exists_neutral_canonicalFlow
#print axioms exists_vacuum_canonicalFlow
end ADM.Quantum.LatticeChart
