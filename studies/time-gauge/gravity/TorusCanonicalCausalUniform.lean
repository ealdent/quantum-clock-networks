import TorusCanonicalCausalControl
import TorusCanonicalCausalPhase

/-! # Nonlinear reduced pulse exchange on arbitrary compact input families -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Causal
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.LocalAction.Torus (chord)
open ADM.Slice.Tidal
open Smear (Profile)
open Fock.Pulse (localUnitary)
open Measurement (epoch signal)
open Pair.Sample (IsPOVM ev ev_eq)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1400000
variable {s c a δ σ ε C : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K : Set Fock.Space} {Z : Set X}


variable {M : Measurement s c a} {N N' : ℝ → ℕ}

/-- A single finite-resolution assertion includes both physical orders.
Neither pulse re-encodes the intermediate state. -/
def Tests (M : Measurement s c a) (p : Profile δ) (q : Profile σ) (b d : Slot)
    (n m : ℕ) (h C : ℝ) (Z : Set X) (K : Set Fock.Space) (ε : ℝ) : Prop :=
  ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ x ∈ K, ∀ r t : Reading a,
    ∀ y ∈ Z, ∀ z ∈ Z, ∀ l j : ℝ, |l| ≤ C → |j| ≤ C →
      Report (M.fire n p b y h β r l) (M.fire m q d z h β t j)
        (twist l j (signal p q b d s c r t y z)) (M.state h x) ε

/-- Uniform also in matched frame, two strengths, two centers and both offsets.
Inputs range over any fixed compact set in the full radiative Fock space. -/
theorem uniform (hp : M.Fires p b N) (hq : M.Fires q d N') (C : ℝ)
    (hZ : IsCompact Z) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Tests M p q b d (N h) (N' h) h C Z K ε := by
  filter_upwards [M.fire_unitary,hp.two hq C hZ hK (half_pos he),hq.two hp C hZ hK (half_pos he)]
    with h hu hl hr β hm x hx r t y hy z hz l j hl' hj
  have hw := twist_unit p q b d s c r t y z l j
  refine ⟨hu _ _ _ _ _ _ _,hu _ _ _ _ _ _ _,hw,?_⟩
  have ht := hl β hm x hx r t y hy z hz l j hl' hj
  have ht' := hr β hm x hx t r z hz y hy j l hj hl'
  rw [exchange p q b d s c r t y z l j,ContinuousLinearMap.smul_apply,map_smul] at ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add ht ?_).trans_eq (add_halves ε))
  rw [← smul_sub,norm_smul,hw,one_mul,norm_sub_rev]
  exact ht'

/-- One cutoff schedule chosen before the compact families, amplitude bound
and experimental accuracy. The individual simulations are retained. -/
theorem program (M : Measurement s c a) (p : Profile δ) (q : Profile σ) (b d : Slot)
    (hc : c ≠ 0) :
    ∃ N : ℝ → ℕ, Tendsto N (𝓝[>] (0:ℝ)) atTop ∧ M.Fires p b N ∧ M.Fires q d N ∧
      ∀ (C : ℝ) {Z : Set X} {K : Set Fock.Space} {ε : ℝ},
      IsCompact Z → IsCompact K → 0 < ε →
      ∀ᶠ h : ℝ in 𝓝[>] 0, Tests M p q b d (N h) (N h) h C Z K ε := by
  obtain ⟨N,hN,hp,hq⟩ := M.fire_pair p q b d hc
  exact ⟨N,hN,hp,hq,fun C _ _ _ hZ hK he => uniform hp hq C hZ hK he⟩

#print axioms uniform
#print axioms program

end ADM.Quantum.Osgood.Quadratic.Canonical.Causal
