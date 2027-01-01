import TorusCanonicalSurfaceBase

/-! # Simultaneous comparison at one arbitrary nonlinear clock reading -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index creator creator_sum creator_zero pulse
  pulse_norm inverseAt wave flipIndex probeFactor arm chance)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1500000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C : ℝ}

theorem free_norm (t : ℝ) (x : Fock.Space) : ‖Fock.flow t x‖ = ‖x‖ := by
  rw [← Fock.incl.norm_map,Fock.flow_apply]
  exact (Fock.time _).norm_map (Fock.incl x)

theorem free_cancel (t : ℝ) (x : Fock.Space) :
    Fock.flow (-t) (Fock.flow t x) = x := by
  rw [← ContinuousLinearMap.mul_apply,← Fock.flow_law.add,neg_add_cancel,
    Fock.flow_law.zero,ContinuousLinearMap.one_apply]

theorem free_cancel' (t : ℝ) (x : Fock.Space) :
    Fock.flow t (Fock.flow (-t) x) = x := by
  simpa only [neg_neg] using free_cancel (-t) x

/-- A common compact set works for the free forward and return orbits. -/
theorem sweep (s c a : ℝ) (hK : IsCompact K) :
    ∃ Y : Set Fock.Space, IsCompact Y ∧ ∀ x ∈ K, ∀ t : Reading a,
      Fock.flow (elapsed s c t) x ∈ Y ∧ Fock.flow (-elapsed s c t) x ∈ Y := by
  let B := |(-4/c)*Real.exp (-s)| * (1 + Real.exp a)
  have hY := ((isCompact_Icc (a:= -B) (b:=B)).prod hK).image Fock.flow_law.joint
  refine ⟨_,hY,fun x hx t => ?_⟩
  have ht : |elapsed s c t| ≤ B := elapsed_bound s c t.property
  refine ⟨⟨(elapsed s c t,x),⟨abs_le.mp ht,hx⟩,rfl⟩,
    ⟨(-elapsed s c t,x),⟨abs_le.mp ?_,hx⟩,rfl⟩⟩
  rwa [abs_neg]

variable (P : Apparatus ρ w D)

/-- Comparison map for OUTPUTS only. The physical input is always P.launched,
from the apparatus's reading-independent P.initial. -/
def compareAt (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) :
    Fock.Space →ₗᵢ[ℂ] ↥neutral where
  toFun x := P.launched h β t (Fock.flow (-elapsed s c t) x)
  map_add' x y := by simp only [Apparatus.launched,map_add]
  map_smul' z x := by simp only [Apparatus.launched,map_smul,RingHom.id_apply]
  norm_map' x := (P.launched_norm h β t _).trans (free_norm _ x)

theorem compare_input (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) (x : Fock.Space) :
    compareAt P h β t (Fock.flow (elapsed s c t) x) = P.launched h β t x := by
  change P.launched h β t _ = _
  rw [free_cancel]

theorem generator_limit (q : Source) (n : ℕ) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ t : Reading a, ∀ x ∈ K,
      ‖(generator P q n h).val (compareAt P h β t x) -
        compareAt P h β t (q.field n x)‖ < ε := by
  obtain ⟨Y,hY,hy⟩ := sweep s c a hK
  filter_upwards [P.value_limit (B:=fun _ : Unit => q.field n) (C:=‖q.field n‖)
    (fun _ => le_rfl) (fun _ => continuous_const) hY he] with h hh β hm t x hx
  have hp := hh β hm _ (hy x hx t).2 t ()
  rw [radiation,radiate_apply,free_cancel'] at hp
  let W := clockU (atPlanck β h) ρ w t.val
  rw [← W.norm_map,map_sub,Apparatus.value,observe_apply] at hp
  dsimp only [W] at hp
  rw [LinearIsometryEquiv.apply_symm_apply] at hp
  exact hp

#print axioms compare_input
#print axioms generator_limit
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
