import SliceWeylExchangeCentral

/-! # Bounded realizations on the full radiative Hilbert space -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Pulse.Exchange
open scoped InnerProductSpace ComplexConjugate Topology
open Filter Set
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 2900
set_option maxHeartbeats 1000000

variable {a b : Mode → ℂ} {d : ℂ}
  (ha : Summable (fun k => ‖a k‖^2)) (h0 : ∀ i, a (0,i) = 0)
  (hb : Summable (fun k => ‖b k‖^2)) (g0 : ∀ i, b (0,i) = 0)

variable {L R : ℝ → Space →L[ℂ] Space}

/-- Strong expansions are required only on finite-particle inputs. -/
def Realizes (A : Module.End ℂ Core) (V : ℝ → Space →L[ℂ] Space) : Prop :=
  ∀ (r : ℝ) (x : Core), HasSum (fun k => coefficient (Complex.I * (r:ℂ)) k •
    embed ((A^k) x)) (V r (embed x))

theorem of_series
    (hc : radiation a ha h0 * radiation b hb g0 - radiation b hb g0 * radiation a ha h0 =
      d • (1 : Module.End ℂ Core))
    (hl : Realizes (radiation a ha h0) L) (hr : Realizes (radiation b hb g0) R)
    (r t : ℝ) :
    L r * R t = Complex.exp (-(r:ℂ) * (t:ℂ) * d) • (R t * L r) := by
  have hl' : Series embed.toLinearMap (radiation a ha h0)
      (conj (Complex.I * (r:ℂ))) (L (-r)) := by
    rw [← imaginary_inverse]
    exact hl (-r)
  rw [← phase_parameter]
  exact ordered (j := embed.toLinearMap) core_dense (radiation_sym ha h0)
    hc (hl r) hl' (hr t)

variable {V W : Space →L[ℂ] Space} {v : ℂ}

theorem on_state (he : V * W = v • (W * V)) (hv : ∀ x, ‖V x‖ = ‖x‖)
    (hw : ∀ x, ‖W x‖ = ‖x‖) (x : Space) :
    ‖(V*W - W*V) x‖ = ‖v - 1‖ * ‖x‖ := by
  rw [he,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    show v • ((W*V) x) - (W*V) x = (v-1) • ((W*V) x) by module,norm_smul]
  change ‖v - 1‖ * ‖W (V x)‖ = _
  rw [hw,hv]

theorem op_norm (he : V * W = v • (W * V)) (hv : ∀ x, ‖V x‖ = ‖x‖)
    (hw : ∀ x, ‖W x‖ = ‖x‖) :
    ‖V*W - W*V‖ = ‖v - 1‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun x => (on_state he hv hw x).le)) ?_
  have h := (V*W - W*V).le_opNorm (embed ground)
  rwa [on_state he hv hw,ground_norm,mul_one,mul_one] at h

theorem commute_iff (he : V * W = v • (W * V)) (hv : ∀ x, ‖V x‖ = ‖x‖)
    (hw : ∀ x, ‖W x‖ = ‖x‖) :
    Commute V W ↔ v = 1 := by
  change V * W = W * V ↔ _
  rw [← sub_eq_zero,← norm_eq_zero,op_norm he hv hw,norm_eq_zero,sub_eq_zero]

#print axioms of_series
#print axioms op_norm
#print axioms commute_iff
end ADM.Slice.Tidal.Fock.Pulse.Exchange
