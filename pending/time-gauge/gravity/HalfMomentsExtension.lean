import HalfMomentsCone
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Tactic.Linarith

/-!
# Positive extension to compactly supported test functions

An ordered space of polynomially dominated functions makes the
positivity-preserving extension available. Its restriction to compactly
supported continuous functions has a representing measure. We retain
the mixed comparison with polynomials needed to control the tails.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Moments
namespace Ray
open Polynomial MeasureTheory
open scoped NNReal CompactlySupported
set_option maxHeartbeats 1500000

private def dominated : Submodule ℝ (ℝ≥0 → ℝ) where
  carrier := {f | ∃ p : ℝ[X], ∀ x : ℝ≥0, |f x| ≤ p.eval (x : ℝ)}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    refine ⟨p+q,fun x => ?_⟩
    rw [Pi.add_apply,eval_add]
    exact (abs_add_le _ _).trans (add_le_add (hp x) (hq x))
  smul_mem' := by
    rintro c f ⟨p,hp⟩
    refine ⟨C |c| * p,fun x => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,eval_mul,eval_C]
    exact mul_le_mul_of_nonneg_left (hp x) (abs_nonneg _)

private def includePoly : ℝ[X] →ₗ[ℝ] dominated where
  toFun p := ⟨fun x => p.eval (x:ℝ),by
    refine ⟨1+p^2,fun x => ?_⟩
    simp only [eval_add,eval_one,eval_pow]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (p.eval (x:ℝ)+1)],
      by nlinarith [sq_nonneg (p.eval (x:ℝ)-1)]⟩⟩
  map_add' p q := Subtype.ext (funext fun _ => eval_add)
  map_smul' c p := Subtype.ext (funext fun x => by
    change ((c • p).eval (x : ℝ)) = c * p.eval (x : ℝ)
    rw [smul_eq_C_mul,eval_mul,eval_C])

private theorem includePoly_inj : Function.Injective includePoly := by
  intro p q h
  apply eq_of_infinite_eval_eq
  apply (Set.Ici_infinite (0:ℝ)).mono
  intro t ht
  exact congrArg (fun f : dominated => f.val ⟨t,ht⟩) h

private def includeCompact : C_c(ℝ≥0,ℝ) →ₗ[ℝ] dominated where
  toFun f := ⟨f,by
    obtain ⟨c,hc⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
    exact ⟨C c,fun x => by simpa [Real.norm_eq_abs] using hc x⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def cone : ConvexCone ℝ dominated where
  carrier := {p | ∀ x : ℝ≥0, 0 ≤ p.val x}
  add_mem' _ hp _ hq x := add_nonneg (hp x) (hq x)
  smul_mem' _ hc _ hp x := mul_nonneg hc.le (hp x)

private theorem extend (L : ℝ[X] →ₗ[ℝ] ℝ) (hL : ∀ p, OnRay p → 0 ≤ L p) :
    ∃ g : dominated →ₗ[ℝ] ℝ, (∀ p, g (includePoly p) = L p) ∧
      ∀ f h : dominated, (∀ x, f.val x ≤ h.val x) → g f ≤ g h := by
  let e := LinearEquiv.ofInjective includePoly includePoly_inj
  let f : dominated →ₗ.[ℝ] ℝ := ⟨LinearMap.range includePoly,L.comp e.symm.toLinearMap⟩
  have hf (p : ℝ[X]) : f (e p) = L p := by
    change L (e.symm (e p)) = L p
    rw [e.symm_apply_apply]
  have pos (x : f.domain) (hx : x.val ∈ cone) : 0 ≤ f x := by
    obtain ⟨p,rfl⟩ := e.surjective x
    rw [hf]
    exact hL _ (fun t ht => hx ⟨t,ht⟩)
  have dense (y : dominated) : ∃ x : f.domain, x.val + y ∈ cone := by
    obtain ⟨p,hp⟩ := y.property
    refine ⟨e p,fun x => ?_⟩
    change 0 ≤ p.eval (x:ℝ) + y.val x
    exact neg_le_iff_add_nonneg.mp ((neg_le_abs _).trans (hp x))
  obtain ⟨g,he,hg⟩ := riesz_extension cone f pos dense
  refine ⟨g,fun p => (he (e p)).trans (hf p),fun a b h => ?_⟩
  have ht := hg (b-a) (fun x => sub_nonneg.mpr (h x))
  rwa [map_sub,sub_nonneg] at ht

theorem compare (L : ℝ[X] →ₗ[ℝ] ℝ) (hL : ∀ p, OnRay p → 0 ≤ L p) :
    ∃ μ : Measure ℝ≥0, IsFiniteMeasureOnCompacts μ ∧
      ∀ (p q : ℝ[X]) (f : C_c(ℝ≥0,ℝ)),
        (∀ x : ℝ≥0, p.eval (x:ℝ) ≤ f x) → (∀ x : ℝ≥0, f x ≤ q.eval (x:ℝ)) →
        L p ≤ ∫ x, f x ∂μ ∧ (∫ x, f x ∂μ) ≤ L q := by
  obtain ⟨g,he,hm⟩ := extend L hL
  let Λ : C_c(ℝ≥0,ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ (g.comp includeCompact)
    (fun f hf => by
      change 0 ≤ g (includeCompact f)
      rw [← map_zero g]
      exact hm 0 _ hf)
  refine ⟨RealRMK.rieszMeasure Λ,by unfold RealRMK.rieszMeasure; infer_instance,?_⟩
  intro p q f hp hq
  rw [RealRMK.integral_rieszMeasure,← he p,← he q]
  exact ⟨hm _ (includeCompact f) hp,hm (includeCompact f) _ hq⟩

#print axioms compare
end Ray
end ADM.Quantum.HalfFock.Moments
