import SliceWeylExchangeSmall
import SliceWeylPulseUnitary

/-! # Exact Weyl exchange on the entire radiative Fock space -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Pulse
open scoped InnerProductSpace ComplexConjugate Topology
open Filter Set
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 2900
set_option maxHeartbeats 1000000

variable {a b : Mode → ℂ} {d : ℂ}
  (ha : Summable (fun k => ‖a k‖^2)) (h0 : ∀ i, a (0,i) = 0)
  (hb : Summable (fun k => ‖b k‖^2)) (g0 : ∀ i, b (0,i) = 0)


/-- A core commutator suffices for exchange of bounded pulses at every amplitude. -/
theorem exchange (hc : radiation a ha h0 * radiation b hb g0 - radiation b hb g0 * radiation a ha h0 =
      d • (1 : Module.End ℂ Core)) (r t : ℝ) :
    U a ha h0 r * U b hb g0 t =
      Complex.exp (-(r:ℂ) * (t:ℂ) * d) • (U b hb g0 t * U a ha h0 r) :=
  Exchange.of_series ha h0 hb g0 hc (U_series ha h0) (U_series hb g0) r t

theorem exchange_sum
    (hd : HasSum (fun k => conj (a k) * b k - conj (b k) * a k) d) (r t : ℝ) :
    U a ha h0 r * U b hb g0 t =
      Complex.exp (-(r:ℂ) * (t:ℂ) * d) • (U b hb g0 t * U a ha h0 r) :=
  exchange ha h0 hb g0 (radiation_comm ha hb h0 g0 hd) r t

theorem exchange_overlap (r t : ℝ) :
    U a ha h0 r * U b hb g0 t =
      Complex.exp (-(r:ℂ) * (t:ℂ) *
        ((∑' k, conj (a k)*b k) - conj (∑' k, conj (a k)*b k))) •
          (U b hb g0 t * U a ha h0 r) :=
  exchange_sum ha h0 hb g0 (skew_sum ha hb) r t

theorem exchange_state (hc : radiation a ha h0 * radiation b hb g0 - radiation b hb g0 * radiation a ha h0 =
      d • (1 : Module.End ℂ Core)) (r t : ℝ) (x : Space) :
    ‖(U a ha h0 r * U b hb g0 t - U b hb g0 t * U a ha h0 r) x‖ =
      ‖Complex.exp (-(r:ℂ) * (t:ℂ) * d) - 1‖ * ‖x‖ :=
  Exchange.on_state (exchange ha h0 hb g0 hc r t) (U_norm ha h0 r) (U_norm hb g0 t) x

theorem exchange_norm (hc : radiation a ha h0 * radiation b hb g0 - radiation b hb g0 * radiation a ha h0 =
      d • (1 : Module.End ℂ Core)) (r t : ℝ) :
    ‖U a ha h0 r * U b hb g0 t - U b hb g0 t * U a ha h0 r‖ =
      ‖Complex.exp (-(r:ℂ) * (t:ℂ) * d) - 1‖ :=
  Exchange.op_norm (exchange ha h0 hb g0 hc r t) (U_norm ha h0 r) (U_norm hb g0 t)

theorem exchange_iff (hc : radiation a ha h0 * radiation b hb g0 - radiation b hb g0 * radiation a ha h0 =
      d • (1 : Module.End ℂ Core)) (r t : ℝ) :
    Commute (U a ha h0 r) (U b hb g0 t) ↔ Complex.exp (-(r:ℂ) * (t:ℂ) * d) = 1 :=
  Exchange.commute_iff (exchange ha h0 hb g0 hc r t) (U_norm ha h0 r) (U_norm hb g0 t)

/-- The group commutator is a scalar on the full space. -/
theorem exchange_loop (hc : radiation a ha h0 * radiation b hb g0 - radiation b hb g0 * radiation a ha h0 =
      d • (1 : Module.End ℂ Core)) (r t : ℝ) :
    U a ha h0 r * U b hb g0 t * U a ha h0 (-r) * U b hb g0 (-t) =
      Complex.exp (-(r:ℂ) * (t:ℂ) * d) • (1 : Space →L[ℂ] Space) := by
  have hs (z : ℂ) (L R : Space →L[ℂ] Space) : z • L * R = z • (L * R) := rfl
  rw [exchange ha h0 hb g0 hc,hs,hs,
    mul_assoc (U b hb g0 t) (U a ha h0 r) (U a ha h0 (-r)),
    (U_pulse ha h0 r).right,mul_one,(U_pulse hb g0 t).right]

#print axioms exchange
#print axioms exchange_sum
#print axioms exchange_state
#print axioms exchange_norm
#print axioms exchange_iff
#print axioms exchange_loop
end ADM.Slice.Tidal.Fock.Pulse
