import GowdyVolumeUVProbe
import GowdyVolumeUVReadPair
import GowdyVolumeUVTailWeak

/-! # Weak reciprocal-momentum response of two position tests -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Rigidity
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
variable {w a b t k : ℝ} {n : ℕ}


open VolumeUVDirect (constLift constLift_ae)
open History (Kin)
open MeasureTheory Set
open Product (site)
variable {U : ℝ → ℝ → Op State} {S : Set ℝ} {T : State →L[ℂ] State}


open VolumeUVDirect (tail_weak)

/-- Compare at fixed strength, after transporting a second field test
from a log area selected without any access to the state or momentum. -/
def compareAt (U : ℝ → ℝ → Op State) (a p : ℝ) (n : ℕ) :=
  (probe U a (readTime a p n) n 2).trans (field n (-2))

def pairAt (a p : ℝ) (n : ℕ) (k : ℝ) :=
  (rotated k (readTime a p n) a n (push 2)).trans (push (-2))

theorem compare_ae (hu : Propagates U) (a p : ℝ) (n : ℕ) (x : State) :
    ∀ᵐ k : ℝ, compareAt U a p n x k = site ground n (pairAt a p n k) (x k) := by
  filter_upwards [field_ae n (-2) (probe U a (readTime a p n) n 2 x),
    probe_ae hu a (readTime a p n) n 2 x] with k h g
  simp only [compareAt,pairAt,Product.site_trans,LinearIsometryEquiv.trans_apply,h,g]

theorem pair_response (a p : ℝ) (hk : k ≠ 0) :
    Tendsto (fun n => ⟪ground.val,pairAt a p n k ground.val⟫_ℂ)
      atTop (𝓝 ((2-phase (p/k))⁻¹)) := by
  refine (double_overlap hk a p).congr fun n => ?_
  rw [LinearIsometryEquiv.inner_map_eq_flip,push_symm]
  rfl

theorem weak_response (hu : Propagates U) (a p : ℝ) (x y : State) :
    Tendsto (fun n => ⟪x,compareAt U a p n y⟫_ℂ)
      atTop (𝓝 (∫ k : ℝ, (2-phase (p/k))⁻¹ * ⟪x k,y k⟫_ℂ)) :=
  tail_weak ground _ (pairAt a p) (compare_ae hu a p)
    (fun k => (2-phase (p/k))⁻¹) (fun _ hk => pair_response a p hk) x y

theorem Sees.compare_eq (ht : Sees U S a T) (p : ℝ)
    (hs : ∀ᶠ n in atTop, readTime a p n ∈ S) (y : State) :
    ∀ᶠ n in atTop, T (compareAt U a p n y) = compareAt U a p n (T y) := by
  filter_upwards [hs] with n h
  simp only [compareAt,LinearIsometryEquiv.trans_apply,ht.now,ht.later _ h]

theorem Sees.response (ht : Sees U S a T) (hu : Propagates U) (p : ℝ)
    (hs : ∀ᶠ n in atTop, readTime a p n ∈ S) (x y : State) :
    (∫ k : ℝ, (2-phase (p/k))⁻¹ * ⟪x k,T y k⟫_ℂ) =
      ∫ k : ℝ, (2-phase (p/k))⁻¹ * ⟪ContinuousLinearMap.adjoint T x k,y k⟫_ℂ := by
  refine tendsto_nhds_unique (weak_response hu a p x (T y))
    ((weak_response hu a p (ContinuousLinearMap.adjoint T x) y).congr' ?_)
  filter_upwards [ht.compare_eq p hs y] with n hn
  rw [ContinuousLinearMap.adjoint_inner_left, hn]

#print axioms compare_ae
#print axioms pair_response
#print axioms weak_response
#print axioms Sees.compare_eq
#print axioms Sees.response

end ADM.Gowdy.VolumeUV.Rigidity
