import SliceHolonomyDomain

/-! # The first-order product rule on a radial coefficient -/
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
variable {T : Transport E}
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [CompleteSpace E]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E}
  {k : ℂ} {h : ℝ} {p u : C(Ω,ℝ)}

omit [CompleteSpace E] in
/-- The permitted scalar factors are affine on the selected lines. This
argument needs just continuity of a transported vector along the line. -/
theorem radial_deriv {Z : Surface} {q : Surface → ℝ} {a : ℝ}
    (hq : ∀ t, q (line G Z t) = t * a)
    (ht : Tendsto (fun t => T.move G (line G Z t) (T.move (line G Z t) A v))
      (𝓝 0) (𝓝 (T.move G A v))) :
    HasDerivAt (fun t => T.move G (line G Z t)
      (q (line G Z t) • T.move (line G Z t) A v)) (a • T.move G A v) 0 := by
  simpa only [hq,smul_move,mul_smul] using
    scaled_curve ((tendsto_const_nhds (x := a)).smul ht)

theorem Principal.weighted {Z : Surface → Ω → Surface}
    (hK : Principal T U M x Z k K) (r : Radial T U 𝒟)
    (Ψ : ↥𝒟) (ha : A ∈ U) (hg : G ∈ U)
    (q : Surface → ℝ) (p : C(Ω,ℝ)) (v : E)
    (hv : ∀ B, Ψ.val B = q B • T.move B A v)
    (hs : ∀ ξ, ∀ᶠ t in 𝓝 (0:ℝ), line G (Z G ξ) t ∈ U)
    (hd : ∀ ξ t, q (line G (Z G ξ) t) = q G + t * p ξ) :
    (K Ψ).val G = k • (M G x).avg p (T.move G A v) +
      q G • (K (r.sectionAt ha v)).val G := by
  let Φ := Ψ - (q G : ℂ) • r.sectionAt ha v
  have hv' (B : Surface) : Φ.val B = (q B - q G) • T.move B A v := by
    simp only [Φ,Submodule.coe_sub,Pi.sub_apply,Submodule.coe_smul,Pi.smul_apply,
      hv,r.section_apply,Complex.coe_smul,sub_smul]
  have h0 : Φ.val G = 0 := by rw [hv',sub_self,zero_smul]
  have hm : (K Φ).val G = k • (M G x).avg p (T.move G A v) := by
    apply hK _ _ hg h0
    intro ξ
    simp only [hv']
    exact radial_deriv (q := fun B => q B - q G) (fun t => by
      dsimp only; rw [hd,add_sub_cancel_left])
      (r.triangle ha hg _ (hs ξ) v)
  apply sub_eq_iff_eq_add.mp
  simpa only [Φ,map_sub,map_smul,Submodule.coe_sub,Pi.sub_apply,Submodule.coe_smul,
    Pi.smul_apply,Complex.coe_smul] using hm

def mark (T : Transport E) (A : Surface) (x : X) (μ : V →L[ℝ] ℝ) (v : E)
    (G : Surface) : E := μ (G x - A x) • T.move G A v

/-- The rank-one principal rules constrain only sections vanishing at
the surface of evaluation. The radial response is left free. -/
structure Marked (T : Transport E) (U : Set Surface) (F : Ω → Frame)
    (M : Surface → X → Readout Ω E) (h : ℝ) (x : X) (l : Cov) where
  Q : X → ℝ
  P : X → ℝ
  pulse : Events.Pulse x Q P l
  repeats : periodic Q ∧ periodic P
  domain : Submodule ℂ (Surface → E)
  radial : Radial T U domain
  marks : ∀ A ∈ U, ∀ μ v, mark T A x μ v ∈ domain
  unit : Module.End ℂ ↥domain
  normal : Module.End ℂ ↥domain
  shift : Module.End ℂ ↥domain
  unit_rule : Principal T U M x (fun A ξ => deform (F ξ) Q 0 A) (-Complex.I * (h:ℂ)) unit
  normal_rule : Principal T U M x (fun A ξ => deform (F ξ) P 0 A) (-Complex.I * (h:ℂ)) normal
  shift_rule : Principal T U M x (fun A ξ => compose (F ξ) Q 0 P 0 A) ((h:ℂ)^2) shift

namespace Marked
variable (r : Marked T U F M h x l)

def center (ha : A ∈ U) (μ : V →L[ℝ] ℝ) (v : E) : ↥r.domain := ⟨_,r.marks A ha μ v⟩

theorem center_apply (ha : A ∈ U) (μ : V →L[ℝ] ℝ) (v : E) (G : Surface) :
    (r.center ha μ v).val G = μ (G x - A x) • T.move G A v := rfl

theorem unit_mark (c : ClassData U F) (H : SmoothFamily F)
    (ha : A ∈ U) (hg : G ∈ U) (μ : V →L[ℝ] ℝ) (v : E) :
    (r.unit (r.center ha μ v)).val G =
      (-Complex.I * (h:ℂ)) • (M G x).avg (N F μ (jet G x)) (T.move G A v) +
      μ (G x - A x) • (r.unit (r.radial.sectionAt ha v)).val G := by
  refine r.unit_rule.weighted r.radial _ ha hg (fun B => μ (B x - A x)) _ v
    (r.center_apply ha μ v) (c.varied _ hg _ r.pulse.plateau r.repeats.1) ?_
  intro ξ t
  dsimp only
  rw [H.N_apply _ (c.common _ hg x),line_apply,add_sub_right_comm,map_add]
  simp [deform,r.pulse.one.self_of_nhds]

theorem normal_mark (c : ClassData U F) (ha : A ∈ U) (hg : G ∈ U)
    (μ : V →L[ℝ] ℝ) (v : E) :
    (r.normal (r.center ha μ v)).val G =
      μ (G x - A x) • (r.normal (r.radial.sectionAt ha v)).val G := by
  have hv := r.normal_rule.weighted r.radial (r.center ha μ v) ha hg (fun B => μ (B x - A x))
    0 v (r.center_apply ha μ v) (c.varied _ hg _ r.pulse.smooth r.repeats.2)
    (fun ξ t => by simp [line_apply,deform,r.pulse.zero])
  simpa only [map_zero,ContinuousLinearMap.zero_apply,smul_zero,zero_add] using hv

/-- No off-center estimate is needed for the spatial term. -/
theorem shift_mark (ha : A ∈ U) {w : C(Ω,ℝ)}
    (hw : ∀ ξ, μ ((jet A x).2 ((F ξ).up (jet A x) l)) = w ξ) (v : E) :
    (r.shift (r.center ha μ v)).val A = (h:ℂ)^2 • (M A x).avg w v := by
  apply r.shift_rule _ _ ha (by simp [r.center_apply])
  intro ξ
  have hd := Events.mark_deriv x (A x) μ v A (compose (F ξ) r.Q 0 r.P 0 A)
  rw [r.pulse.raised,hw] at hd
  simpa only [center_apply,smul_move,T.undo,Events.mark] using hd

#print axioms Principal.weighted
#print axioms unit_mark
#print axioms normal_mark
#print axioms shift_mark
end Marked
end ADM.Slice.Holonomy
