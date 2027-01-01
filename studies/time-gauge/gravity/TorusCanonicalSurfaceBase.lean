import SliceFluxRecord
import TorusCanonicalKick
import TorusCanonicalEffectsBorn

/-! # Polarized radiative graph generators in a finite neutral apparatus -/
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

/-- A graph and a smooth pair of electric and magnetic test tensors in flux convention. -/
structure Source where
  T : R
  space : Spacelike T
  F : Data

namespace Source
variable (q : Source)

def array : Fock.Mode → ℂ := creator q.T q.F

theorem sum : Summable (fun k => ‖q.array k‖ ^ 2) := creator_sum q.space q.F

theorem zero (i : Fin 2) : q.array (0,i) = 0 := creator_zero q.T q.F i

/-- Compress only the linear field, prior to exponentiation. -/
def field (n : ℕ) : Device := Fock.Bounded.B n q.array q.sum q.zero

theorem field_sa (n : ℕ) : IsSelfAdjoint (q.field n) :=
  Fock.Bounded.B_sa n q.sum q.zero

theorem field_norm (n : ℕ) :
    ‖q.field n‖ ≤ Real.sqrt ((∑' i, ‖q.array i‖ ^ 2) * (4 * (n:ℝ) + 2)) :=
  Fock.Bounded.B_norm n q.sum q.zero

theorem field_exact {x : Fock.Core} {n m : ℕ} (hx : Fock.Bounded.Below m x) (hn : m+1 ≤ n) :
    q.field n (Fock.embed x) = Fock.embed (ADM.Slice.GraphFlux.observable q.space q.F x) :=
  Fock.Bounded.B_exact q.sum q.zero hx hn

def ideal (l : ℝ) : Device := pulse q.space q.F l

theorem ideal_norm (l : ℝ) (x : Fock.Space) : ‖q.ideal l x‖ = ‖x‖ :=
  pulse_norm q.space q.F l x

theorem ideal_joint : Continuous (fun p : ℝ × Fock.Space => q.ideal p.1 p.2) :=
  Fock.Pulse.U_joint q.sum q.zero

theorem cutoff (C : ℝ) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, ∀ l : ℝ, |l| ≤ C →
      ‖kick l (q.field n) x - q.ideal l x‖ < ε :=
  Kick.cutoff_compact q.sum q.zero C hK he
end Source

variable (P : Apparatus ρ w D)

/-- A finite TT instrument with the apparatus's existing reserve and clock band. -/
def generator (q : Source) (n : ℕ) (h : ℝ) : instruments := P.fixed h (q.field n)

theorem generator_sa (q : Source) (n : ℕ) (h : ℝ) :
    IsSelfAdjoint (generator P q n h).val := P.fixed_self h (q.field_sa n)

theorem generator_norm (q : Source) (n : ℕ) (h : ℝ) :
    ‖(generator P q n h).val‖ ≤ Real.sqrt ((∑' i, ‖q.array i‖ ^ 2) * (4 * (n:ℝ) + 2)) :=
  (P.fixed_norm h _).trans (q.field_norm n)

/-- The physical kick is the exponential of a finite generator. Its settings contain
neither the frame of the subsequently matched run nor the common chart reading. -/
def fire (q : Source) (n : ℕ) (h l : ℝ) : instruments :=
  ⟨kick l (generator P q n h).val,mem_instruments.mpr
    ⟨_,Kick.supported (P.fixed_support h _) l,
      Kick.supported_star (P.fixed_support h _) (generator_sa P q n h) l⟩⟩

theorem fire_unitary (q : Source) (n : ℕ) (h l : ℝ) :
    (fire P q n h l).val ∈ unitary End := kick_unitary l (generator_sa P q n h)

theorem fire_norm (q : Source) (n : ℕ) (h l : ℝ) (x : ↥neutral) :
    ‖(fire P q n h l).val x‖ = ‖x‖ := kick_norm l (generator_sa P q n h) x

theorem fire_support (q : Source) (n : ℕ) (h l : ℝ) :
    Supported (D.sites (P.level h) ∪ Pair.band (P.band h)) (fire P q n h l).val :=
  Kick.supported (P.fixed_support h _) l

#print axioms Source.field_exact
#print axioms Source.cutoff
#print axioms generator_norm
#print axioms fire_unitary
#print axioms fire_support
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
