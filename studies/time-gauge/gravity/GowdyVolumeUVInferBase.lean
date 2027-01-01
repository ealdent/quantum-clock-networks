import GowdyVolumeUVUnique
import GowdyVolumeUVRead

/-! # Commutation with probes from every slice, without momentum locality -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)
open VolumeUVZeno (compressed factor Step Locality project_inner)
open VolumeUVCdf (cdf_shift cdf_top cdf_bot)
open Product (site)
open ArealFree (lift)
open VolumeUVComm (tensor_exists)

/-- Observational input: composition and the evolution of the individual
pair algebras. There is no assumption about the momentum action of U. -/
structure Propagates (U : ℝ → ℝ → Op State) : Prop where
  compose : ∀ a b c x, U b c (U a b x) = U a c x
  pair : ∀ a b i (W : Op Oscillator) (x : State), ∀ᵐ k : ℝ,
    U a b (lift (site ground i W) x) k = site ground i (rotated k a b i W) (U a b x k)

variable {U : ℝ → ℝ → Op State}

theorem Implements.propagates (h : Implements U) : Propagates U := ⟨h.compose,h.pair⟩

theorem Propagates.self (h : Propagates U) (a : ℝ) (x : State) : U a a x = x :=
  (U a a).injective (h.compose a a a x)

/-- A probe transported from any other slice to the reference slice. -/
def transported (U : ℝ → ℝ → Op State) (s a : ℝ) (i : ℕ) (W : Op Oscillator) : Op State :=
  ((U a s).trans (lift (site ground i W))).trans (U s a)

theorem Propagates.transported_ae (h : Propagates U) (s a : ℝ) (i : ℕ) (W : Op Oscillator)
    (x : State) : ∀ᵐ k : ℝ, transported U s a i W x k = site ground i (rotated k s a i W) (x k) := by
  filter_upwards [h.pair s a i W (U a s x)] with k hk
  rw [transported,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,
    hk,h.compose,h.self]

theorem Propagates.covariant (h : Propagates U) (s a b : ℝ) (i : ℕ)
    (W : Op Oscillator) (x : State) :
    U a b (transported U s a i W x) = transported U s b i W (U a b x) := by
  simp only [transported,LinearIsometryEquiv.trans_apply,h.compose]

theorem Propagates.same (h : Propagates U) {V : ℝ → ℝ → Op State} (hV : Propagates V)
    (s a : ℝ) (i : ℕ) (W : Op Oscillator) (x : State) :
    transported U s a i W x = transported V s a i W x := by
  apply Lp.ext
  filter_upwards [h.transported_ae s a i W x,hV.transported_ae s a i W x]
    with k h₁ h₂
  exact h₁.trans h₂.symm

theorem Propagates.commutes (h : Propagates U) (t s : ℝ) (i : ℕ) (W : Op Oscillator)
    (x : State) : difference U t (transported U s 0 i W x) =
      transported U s 0 i W (difference U t x) := by
  have hv := (implements_flow (fun _ => 0)).propagates
  rw [difference,LinearIsometryEquiv.trans_apply,h.covariant,h.same hv s t,
    hv.covariant,hv.same h s 0,LinearIsometryEquiv.trans_apply]

theorem Propagates.site_commutes (h : Propagates U) (t : ℝ) (w : ℕ × Op Oscillator)
    (x : State) : difference U t (lift (probe w) x) = lift (probe w) (difference U t x) := by
  simpa only [transported,LinearIsometryEquiv.trans_apply,h.self,probe]
    using h.commutes t 0 w.1 w.2 x

theorem Propagates.envelope (h : Propagates U) (t : ℝ) (f : Weyl.H) :
    ∃ g : Weyl.H, ∀ v : Radiation, difference U t (tensor f v) = tensor g v :=
  tensor_exists (W := probe) probes_total (h.site_commutes t) vacuum_unit f

#print axioms Propagates
#print axioms Implements.propagates
#print axioms Propagates.self
#print axioms transported
#print axioms Propagates.transported_ae
#print axioms Propagates.covariant
#print axioms Propagates.same
#print axioms Propagates.commutes
#print axioms Propagates.site_commutes
#print axioms Propagates.envelope

end ADM.Gowdy.VolumeUV
