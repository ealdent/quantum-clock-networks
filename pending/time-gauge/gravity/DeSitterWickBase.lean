import DeSitterBurstDecay
import EinsteinCollinearForcing

/-! # Signed amplitudes for the spatial cubic on the physical tensor sector -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)

/-- True means creation, false means annihilation. -/
abbrev Signs := Bool × Bool × Bool

def flip (j : Signs) : Signs := (!j.1,!j.2.1,!j.2.2)

@[simp] theorem flip_flip (j : Signs) : flip (flip j) = j := by simp [flip]

def loss (g : Triad) (j : Signs) : ℝ :=
  (if j.1 then 0 else siteK g.a) + (if j.2.1 then 0 else siteK g.b) +
    (if j.2.2 then 0 else siteK g.d)

abbrev Coeffs (e : Catalog) := Ordered e → Signs → ℂ

/-- The opposite circular orientation has the negative coefficient. -/
def Hermitian (e : Catalog) (B : Coeffs e) : Prop :=
  ∀ g j, B g (flip j) = -conj (B g j)

/-- The decay constant may depend on the total annihilated frequency. -/
def Decay (e : Catalog) (B : Coeffs e) : Prop :=
  ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, ∀ (g : Ordered e) (j : Signs),
    loss g.val j ≤ M → ‖B g j‖ ≤ C / (Burst.sumK g.val)^4

def signed (j : Bool) (z : ℂ) : ℂ := if j then z else conj z

@[simp] theorem signed_flip (j : Bool) (z : ℂ) : signed (!j) z = conj (signed j z) := by
  cases j <;> simp [signed]

def instant (c t : ℝ) (g : Triad) (j : Signs) : ℂ :=
  (V g : ℂ) * (4 * Triad.factor) *
    signed j.1 (Triad.amp c (siteK g.a) t) *
    signed j.2.1 (Triad.amp c (siteK g.b) t) *
    signed j.2.2 (Triad.amp c (siteK g.d) t)

theorem instant_flip (c t : ℝ) (g : Triad) (j : Signs) :
    instant c t g (flip j) = -conj (instant c t g j) := by
  simp only [instant,flip,signed_flip,Triad.factor_eq,map_mul,map_pow,Complex.conj_ofReal,
    Complex.conj_I,map_ofNat]
  ring

theorem instant_hermitian (e : Catalog) (c t : ℝ) :
    Hermitian e (fun g => instant c t g.val) := fun _ _ => instant_flip _ _ _ _

theorem instant_vacuum (c t : ℝ) (g : Triad) :
    instant c t g (true,true,true) = (V g:ℂ) * g.amplitude₃ c t := by
  simp only [instant,signed,if_true,Triad.amplitude₃,Triad.amplitude]
  ring

theorem Decay.pure {e : Catalog} {B : Coeffs e} (h : Decay e B) :
    Summable (fun g => ‖B g (true,true,true)‖^2) := by
  obtain ⟨C,hc⟩ := h 0 le_rfl
  exact Burst.summable e _ C (fun g => hc _ _ (by simp [loss]))

#print axioms instant_flip
#print axioms instant_vacuum
#print axioms Decay.pure
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
