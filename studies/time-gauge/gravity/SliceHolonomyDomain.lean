import SliceHolonomyBase

/-! # Comparing sections in a moving fiber without differentiating transport -/
noncomputable section
namespace ADM.Slice.Holonomy
open Pair Filter Set
open ContinuousMeter (Readout N SmoothFamily)
open Endpoint.TwoSite (FitsAt Pulses periodic)
open LocalAction (ClassData Stays LawAt)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1700000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A G C : Surface} {U : Set Surface}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟}
  {x y : X} {P Q : X → ℝ} {l : Cov} {μ ν : V →L[ℝ] ℝ} {v : E}

variable {T : Transport E} {b : Type} {l' : Filter b} {Y : b → Surface}

/-- Only behavior at zeros of sections is prescribed. -/
def Fades (𝒟 : Submodule ℂ (Surface → E)) (A : Surface) (l : Filter b) (Y : b → Surface) : Prop :=
  ∀ Ψ : ↥𝒟, Ψ.val A = 0 → Tendsto (fun t => ‖Ψ.val (Y t)‖) l (𝓝 0)

/-- The domain contains radial sections from any admitted base, and has
norm continuity at zeros along lines remaining in the patch. -/
structure Radial (T : Transport E) (U : Set Surface) (𝒟 : Submodule ℂ (Surface → E)) : Prop where
  mem : ∀ A ∈ U, ∀ v, T.ray A v ∈ 𝒟
  lines : ∀ A ∈ U, ∀ Z, (∀ᶠ t : ℝ in 𝓝 0, line A Z t ∈ U) →
    Fades 𝒟 A (𝓝 (0:ℝ)) (line A Z)

namespace Radial
variable (r : Radial T U 𝒟)

def sectionAt (ha : A ∈ U) (v : E) : ↥𝒟 := ⟨_,r.mem A ha v⟩

theorem section_apply (ha : A ∈ U) (v : E) (G : Surface) :
    (r.sectionAt ha v).val G = T.move G A v := rfl

include r

/-- The anchor C need not be the limit surface A. Subtract the section
from C matching the value at A, then use only isometry and reversal. -/
theorem to_anchor (hc : C ∈ U) (hz : Fades 𝒟 A l' Y) (Ψ : ↥𝒟) :
    Tendsto (fun t => T.move C (Y t) (Ψ.val (Y t))) l' (𝓝 (T.move C A (Ψ.val A))) := by
  let Φ := r.sectionAt hc (T.move C A (Ψ.val A))
  have h0 : (Ψ - Φ).val A = 0 := by
    change Ψ.val A - T.move A C (T.move C A (Ψ.val A)) = 0
    rw [T.undo,sub_self]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (hz _ h0).congr' (Eventually.of_forall fun t => ?_)
  change ‖Ψ.val (Y t) - T.move (Y t) C (T.move C A (Ψ.val A))‖ = _
  rw [← (T.move C (Y t)).norm_map (Ψ.val (Y t) - _),map_sub,T.undo]

theorem along (ha : A ∈ U) (Z : Surface)
    (hZ : ∀ᶠ t : ℝ in 𝓝 0, line A Z t ∈ U) (Ψ : ↥𝒟) :
    Tendsto (fun t => T.move A (line A Z t) (Ψ.val (line A Z t))) (𝓝 0) (𝓝 (Ψ.val A)) := by
  simpa only [T.refl] using r.to_anchor ha (r.lines A ha Z hZ) Ψ

/-- Infinitesimal consistency along lines, far weaker than an exact triangle
identity. No division by the line parameter and no regularity of T is used. -/
theorem triangle (ha : A ∈ U) (hg : G ∈ U) (Z : Surface)
    (hZ : ∀ᶠ t : ℝ in 𝓝 0, line G Z t ∈ U) (v : E) :
    Tendsto (fun t => T.move G (line G Z t) (T.move (line G Z t) A v)) (𝓝 0)
      (𝓝 (T.move G A v)) :=
  r.along hg Z hZ (r.sectionAt ha v)

end Radial

theorem scaled_curve {φ : ℝ → E} (ht : Tendsto φ (𝓝 0) (𝓝 v)) :
    HasDerivAt (fun t : ℝ => t • φ t) v 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  change t ≠ 0 at ht'
  rw [zero_add,zero_smul,sub_zero,inv_smul_smul₀ ht']

theorem smul_move (T : Transport E) (A G : Surface) (c : ℝ) (v : E) :
    T.move A G (c • v) = c • T.move A G v := by
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul]

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [CompleteSpace E]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E}
  {k : ℂ} {h : ℝ} {p u : C(Ω,ℝ)}

/-- Only vanishing inputs are tested. Every pointwise zeroth-order term
automatically drops out of this principal rule. -/
def Principal (T : Transport E) (U : Set Surface) (M : Surface → X → Readout Ω E)
    (x : X) (Z : Surface → Ω → Surface) (k : ℂ) (K : Module.End ℂ ↥𝒟) : Prop :=
  ∀ (Ψ : ↥𝒟) A, A ∈ U → Ψ.val A = 0 → ∀ (p : C(Ω,ℝ)) (v : E),
    (∀ ξ, HasDerivAt (fun t => T.move A (line A (Z A ξ) t)
      (Ψ.val (line A (Z A ξ) t))) (p ξ • v) 0) →
    (K Ψ).val A = k • (M A x).avg p v

/-- Consequence for a section with nonzero value, keeping the full radial
response as an explicit term. -/
theorem Principal.full {Z : Surface → Ω → Surface}
    (hK : Principal T U M x Z k K) (r : Radial T U 𝒟)
    (Ψ : ↥𝒟) (ha : A ∈ U) (p : C(Ω,ℝ)) (v : E)
    (hd : ∀ ξ, HasDerivAt (fun t => T.move A (line A (Z A ξ) t)
      (Ψ.val (line A (Z A ξ) t))) (p ξ • v) 0) :
    (K Ψ).val A = k • (M A x).avg p v + (K (r.sectionAt ha (Ψ.val A))).val A := by
  let Φ := r.sectionAt ha (Ψ.val A)
  have h0 : (Ψ - Φ).val A = 0 := by
    change Ψ.val A - T.move A A (Ψ.val A) = 0
    rw [T.refl,sub_self]
  apply sub_eq_iff_eq_add.mp
  change (K Ψ - K Φ).val A = _
  rw [← map_sub]
  apply hK _ _ ha h0
  intro ξ
  simpa only [Submodule.coe_sub,Pi.sub_apply,Φ,r.section_apply,map_sub,T.undo]
    using (hd ξ).sub_const (Ψ.val A)

#print axioms Radial.to_anchor
#print axioms Radial.triangle
#print axioms scaled_curve
#print axioms Principal.full
end ADM.Slice.Holonomy
