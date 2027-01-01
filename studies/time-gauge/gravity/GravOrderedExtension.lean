import GravOrderedReal

/-! Order extension and compact-test representation, adapting HalfMomentsExtension
to polynomial domination on the full variance–Chern half-plane. -/
noncomputable section
namespace ADM.Quantum.GravStationary.Ordered
open Polynomial HalfFock.Moments MeasureTheory
open scoped NNReal CompactlySupported
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1300000

private def dominated : Submodule ℝ (K → ℝ) where
  carrier := {f | ∃ p : RealPoly, ∀ x : K, |f x| ≤ atR x p}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    refine ⟨p+q,fun x => ?_⟩
    rw [Pi.add_apply,map_add]
    exact (abs_add_le _ _).trans (add_le_add (hp x) (hq x))
  smul_mem' := by
    rintro c f ⟨p,hp⟩
    refine ⟨|c| • p,fun x => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,atR_smul]
    exact mul_le_mul_of_nonneg_left (hp x) (abs_nonneg _)

private def includePoly : RealPoly →ₗ[ℝ] dominated where
  toFun p := ⟨fun x => atR x p,1+p^2,cushion p⟩
  map_add' p q := Subtype.ext (funext fun x => map_add (atR x) p q)
  map_smul' c p := Subtype.ext (funext fun x => atR_smul c p x)

private theorem includePoly_inj : Function.Injective includePoly := by
  intro p q h
  apply atR_ext
  intro x
  exact congrArg (fun f : dominated => f.val x) h

private def includeCompact : C_c(K,ℝ) →ₗ[ℝ] dominated where
  toFun f := ⟨f,by
    obtain ⟨c,hc⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
    exact ⟨c • (1:RealPoly),fun x => by simpa [Real.norm_eq_abs,atR_smul] using hc x⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def cone : ConvexCone ℝ dominated where
  carrier := {p | ∀ x : K, 0 ≤ p.val x}
  add_mem' _ hp _ hq x := add_nonneg (hp x) (hq x)
  smul_mem' _ hc _ hp x := mul_nonneg hc.le (hp x)

private theorem extend (L : RealPoly →ₗ[ℝ] ℝ) (hL : ∀ p, OnK p → 0 ≤ L p) :
    ∃ g : dominated →ₗ[ℝ] ℝ, (∀ p, g (includePoly p) = L p) ∧
      ∀ f h : dominated, (∀ x, f.val x ≤ h.val x) → g f ≤ g h := by
  let e := LinearEquiv.ofInjective includePoly includePoly_inj
  let f : dominated →ₗ.[ℝ] ℝ := ⟨LinearMap.range includePoly,L.comp e.symm.toLinearMap⟩
  have hf (p : RealPoly) : f (e p) = L p := by
    change L (e.symm (e p)) = L p
    rw [e.symm_apply_apply]
  have pos (x : f.domain) (hx : x.val ∈ cone) : 0 ≤ f x := by
    obtain ⟨p,rfl⟩ := e.surjective x
    rw [hf]
    exact hL _ hx
  have dense (y : dominated) : ∃ x : f.domain, x.val + y ∈ cone := by
    obtain ⟨p,hp⟩ := y.property
    refine ⟨e p,fun x => ?_⟩
    change 0 ≤ atR x p + y.val x
    exact neg_le_iff_add_nonneg.mp ((neg_le_abs _).trans (hp x))
  obtain ⟨g,he,hg⟩ := riesz_extension cone f pos dense
  refine ⟨g,fun p => (he (e p)).trans (hf p),fun a b h => ?_⟩
  have ht := hg (b-a) (fun x => sub_nonneg.mpr (h x))
  rwa [map_sub,sub_nonneg] at ht

theorem compare (L : RealPoly →ₗ[ℝ] ℝ) (hL : ∀ p, OnK p → 0 ≤ L p) :
    ∃ μ : Measure K, IsFiniteMeasureOnCompacts μ ∧
      ∀ (p q : RealPoly) (f : C_c(K,ℝ)),
        (∀ x : K, atR x p ≤ f x) → (∀ x : K, f x ≤ atR x q) →
        L p ≤ ∫ x, f x ∂μ ∧ (∫ x, f x ∂μ) ≤ L q := by
  obtain ⟨g,he,hm⟩ := extend L hL
  let Λ : C_c(K,ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ (g.comp includeCompact)
    (fun f hf => by
      change 0 ≤ g (includeCompact f)
      rw [← map_zero g]
      exact hm 0 _ hf)
  refine ⟨RealRMK.rieszMeasure Λ,by unfold RealRMK.rieszMeasure; infer_instance,?_⟩
  intro p q f hp hq
  rw [RealRMK.integral_rieszMeasure,← he p,← he q]
  exact ⟨hm _ (includeCompact f) hp,hm (includeCompact f) _ hq⟩

#print axioms compare
end ADM.Quantum.GravStationary.Ordered
