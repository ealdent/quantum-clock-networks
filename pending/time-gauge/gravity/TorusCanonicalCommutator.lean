import TorusCanonicalWords

/-! # Commutator limit on the physical encoding -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c} {K : Set Fock.Space} {ε C : ℝ}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (J : Reserve E)

namespace Measurement
variable {T : Type} [TopologicalSpace T] [CompactSpace T] {B : T → Device}
  (M : Measurement s c a)

variable {T' : Type} [TopologicalSpace T'] [CompactSpace T'] {G : T' → Device} {bG : ℝ}

/-- The same schedule is used in the two orders. -/
theorem commutator_family (hb : ∀ i, ‖B i‖ ≤ C)
    (hc : ∀ x, Continuous (fun i => B i x)) (hg : ∀ j, ‖G j‖ ≤ bG)
    (hd : ∀ x, Continuous (fun j => G j x)) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ r t : Reading a, ∀ i j,
      ‖(M.sample h β r (B i) * M.sample h β t (G j) -
          M.sample h β t (G j) * M.sample h β r (B i)) (M.prepare h x) -
        M.prepare h ((radiation s c r (B i) * radiation s c t (G j) -
          radiation s c t (G j) * radiation s c r (B i)) x)‖ < ε := by
  let F : T ⊕ T' → Device := Sum.elim B G
  have hf (z) : ‖F z‖ ≤ max C bG := by
    cases z with
    | inl i => exact (hb i).trans (le_max_left _ _)
    | inr j => exact (hg j).trans (le_max_right _ _)
  have hf' (x) : Continuous (fun z => F z x) :=
    continuous_sum_dom.mpr ⟨hc _,hd _⟩
  filter_upwards [M.words hf hf' hK (half_pos he) 2] with h hh β hm x hx r t i j
  have h₁ := hh β hm x hx [(r,Sum.inl i),(t,Sum.inr j)] le_rfl
  have h₂ := hh β hm x hx [(t,Sum.inr j),(r,Sum.inl i)] le_rfl
  simp only [reported,predicted,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,F,Sum.elim_inl,Sum.elim_inr] at h₁ h₂
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,map_sub,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves ε))

theorem commutator (B G : Device) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ r t : Reading a,
      ‖(M.sample h β r B * M.sample h β t G -
          M.sample h β t G * M.sample h β r B) (M.prepare h x) -
        M.prepare h ((radiation s c r B * radiation s c t G -
          radiation s c t G * radiation s c r B) x)‖ < ε := by
  filter_upwards [M.commutator_family
    (B := fun _ : Unit => B) (C := ‖B‖) (fun _ => le_rfl) (fun _ => continuous_const)
    (G := fun _ : Unit => G) (bG := ‖G‖) (fun _ => le_rfl) (fun _ => continuous_const) hK he]
    with h hh β hm x hx r t
  exact hh β hm x hx r t () ()

#print axioms commutator_family
#print axioms commutator

end Measurement

end ADM.Quantum.Osgood.Quadratic.Canonical
