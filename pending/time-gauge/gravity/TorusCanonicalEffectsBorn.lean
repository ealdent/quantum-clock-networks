import TorusCanonicalEffectsPOVM

/-! # Born probabilities on the actual propagated input -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Apparatus
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick.Infinite (AllOcc neutral End momentum)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
open Fock.Convention (convert)
open Pair.Sample (Positive ev IsPOVM)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E}
  {D : Layout J} (P : Apparatus ρ w D)
variable {K : Set Fock.Space} {ε C : ℝ}

/-- The state used in a physical run. -/
def launched (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) (x : Fock.Space) : ↥neutral :=
  clockU (atPlanck β h) ρ w t.val (P.initial h x)

theorem launched_norm (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) (x : Fock.Space) :
    ‖P.launched h β t x‖ = ‖x‖ := by
  rw [launched,LinearIsometryEquiv.norm_map,LinearIsometry.norm_map]

/-- Ideal Born weight under free radiative propagation. -/
def ideal (s c t : ℝ) (B : Device) (x : Fock.Space) : ℝ :=
  let y := Fock.flow (elapsed s c t) x
  (⟪y,B y⟫_ℂ).re

theorem ideal_eq (s c t : ℝ) (B : Device) (x : Fock.Space) :
    ideal s c t B x = (⟪x,radiation s c t B x⟫_ℂ).re := by
  rw [← Fock.flow_law.inner (elapsed s c t) x (radiation s c t B x),radiation,radiate_undo]
  rfl

@[simp] theorem ideal_one (s c t : ℝ) (x : Fock.Space) :
    ideal s c t 1 x = ‖x‖^2 := by
  unfold ideal
  dsimp only
  rw [ContinuousLinearMap.one_apply,Fock.flow_law.inner]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) x

theorem born_bound (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) (B : Device) (x : Fock.Space) :
    |ev (P.launched h β t x) (P.fixed h B).val - ideal s c t B x| ≤
      ‖x‖ * ‖P.value h β t B (P.initial h x) - P.initial h (radiation s c t B x)‖ := by
  have hi : ev (P.launched h β t x) (P.fixed h B).val =
      (⟪P.initial h x,P.value h β t B (P.initial h x)⟫_ℂ).re := by
    rw [value,observe_apply,← (clockU (atPlanck β h) ρ w t.val).inner_map_map,
      LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [hi,ideal_eq,← (P.initial h).inner_map_map x (radiation s c t B x),← Complex.sub_re,
    ← inner_sub_right]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq (by
    rw [LinearIsometry.norm_map]))

/-- One scale threshold handles the full bounded, strongly continuous compact family. -/
theorem born_family {T : Type} [TopologicalSpace T] [CompactSpace T] {B : T → Device}
    (hb : ∀ i, ‖B i‖ ≤ C) (hc : ∀ x, Continuous (fun i => B i x))
    (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ t : Reading a, ∀ i,
        |ev (P.launched h β t x) (P.fixed h (B i)).val - ideal s c t (B i) x| < ε := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  have hp : 0 < |M| + 1 := by positivity
  filter_upwards [P.value_limit hb hc hK (div_pos he hp)] with h hh β hm x hx t i
  have hB : ‖x‖ ≤ |M| + 1 :=
    (hM x hx).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  refine (P.born_bound h β t (B i) x).trans_lt ?_
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hB (norm_nonneg _)).trans_lt
    ((lt_div_iff₀ hp).mp (hh β hm x hx t i))

theorem born_limit (B : Device) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ t : Reading a,
        |ev (P.launched h β t x) (P.fixed h B).val - ideal s c t B x| < ε := by
  filter_upwards [P.born_family (B:=fun _ : Unit => B) (C:=‖B‖)
    (fun _ => le_rfl) (fun _ => continuous_const) hK he] with h hh β hm x hx t
  exact hh β hm x hx t ()

theorem failure_limit (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ t : Reading a, ev (P.launched h β t x) (P.failure h) < ε := by
  filter_upwards [P.born_limit 1 hK he] with h hh β hm x hx t
  have h1 := hh β hm x hx t
  rw [ideal_one,abs_sub_comm] at h1
  rw [failure,map_sub,Pair.Sample.ev_one,launched_norm]
  exact (le_abs_self _).trans_lt h1

#print axioms born_bound
#print axioms born_family
#print axioms born_limit
#print axioms failure_limit
end ADM.Quantum.Osgood.Quadratic.Canonical.Apparatus
