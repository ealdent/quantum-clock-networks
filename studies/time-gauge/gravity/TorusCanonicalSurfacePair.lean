import TorusCanonicalSurfaceSchedule

/-! # Ordered products of two graph pulses at a common physical time -/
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

variable {P : Apparatus ρ w D} {N N' : ℝ → ℕ} {p q : Source}

/-- The outer pulse is tested on the whole compact orbit of the inner one.
The right-hand pulse acts first. -/
theorem Fires.two (hp : Fires P N p) (hq : Fires P N' q)
    (C : ℝ) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ t : Reading a, ∀ x ∈ K, ∀ l m : ℝ, |l| ≤ C → |m| ≤ C →
        ‖((fire P p (N h) h l).val * (fire P q (N' h) h m).val) (compareAt P h β t x) -
          compareAt P h β t ((p.ideal l * q.ideal m) x)‖ < ε := by
  have hY := ((isCompact_Icc (a:= -C) (b:=C)).prod hK).image q.ideal_joint
  filter_upwards [hp C hY (half_pos he),hq C hK (half_pos he)]
    with h ho hi β hm t x hx l m hl hM
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((fire P p (N h) h l).val (compareAt P h β t (q.ideal m x))) _).trans_lt ?_
  rw [← map_sub,fire_norm]
  exact (add_lt_add (hi β hm t x hx m hM)
    (ho β hm t _ ⟨(m,x),⟨abs_le.mp hM,hx⟩,rfl⟩ l hl)).trans_eq (add_halves _)

/-- The reference graph can differ from the tested graph. The index is a signed
mode with polarization and quadrature, independent of the physical clock reading. -/
structure Trial where
  test : Source
  reference : R
  admissible : Spacelike reference
  index : Index

namespace Trial
variable (b : Trial)

/-- Ordinary graph tests are first put in flux convention. -/
def detector : Source := ⟨b.test.T,b.test.space,inverseAt b.test.T b.test.F⟩
def standard : Source := ⟨b.reference,b.admissible,ADM.Slice.GraphFlux.wave b.reference (flipIndex b.index)⟩
def strength : ℝ := (probeFactor b.index)⁻¹

def target (r : ℝ) (bit : Bool) : Device :=
  ADM.Slice.GraphFlux.port b.test.space b.admissible b.test.F b.index r bit

theorem target_eq (r : ℝ) (bit : Bool) :
    b.target r bit = (1/2:ℝ) • (b.detector.ideal r * b.standard.ideal b.strength -
      arm bit • (b.standard.ideal b.strength * b.detector.ideal r)) := rfl

theorem target_complete (r : ℝ) (x : Fock.Space) :
    ‖b.target r false x‖^2 + ‖b.target r true x‖^2 = ‖x‖^2 :=
  ADM.Slice.GraphFlux.ports_complete b.test.space b.admissible b.test.F b.index r x

theorem target_sq (r : ℝ) (bit : Bool) (x : Fock.Space) :
    ‖b.target r bit x‖^2 =
      (1 + (if bit then 1 else -1) * Real.sin
        (2*r*TorusSpace.avg (ADM.Slice.GraphFlux.dot b.test.F (ADM.Slice.GraphFlux.wave b.test.T b.index)))) / 2 *
      ‖x‖^2 := ADM.Slice.GraphFlux.port_sq b.test.space b.admissible b.test.F b.index r bit x

theorem yes (r : ℝ) (x : Fock.Space) :
    ‖b.target r true x‖^2 = chance b.admissible x b.index b.test.T b.test.F r := by
  rw [chance,dif_pos b.test.space]
  rfl

end Trial
#print axioms Fires.two
#print axioms Trial.target_eq
#print axioms Trial.target_sq
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
