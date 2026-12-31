import GraphKinematicsCarrier

/-! # Adjoint-domain membership forbids an order-two response on any atom -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

namespace Mode
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {D : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    {s : Positions D (Lp ℂ 2 μ)} {q : Tensor D} {W : s.Potential} {H : s.Operator}
    {x : Lp ℂ 2 μ} {d : D → Lp ℂ 2 μ}

variable {P : Sector s d} {z a b : Ω → ℕ → ℂ} {m : ℕ}

theorem Carrier.bound_d (c : Carrier P z a b m) (n : ℕ) :
    ∀ᵐ x ∂μ, ‖d (c.test n) x‖ ≤ c.B x ^ 2 + c.B x ^ 2 := by
  filter_upwards [c.bound,P.variation (c.test n)] with x h he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h n
  have hp := (norm_nonneg _).trans h₁
  rw [he,c.deriv,pow_two]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul _ (P.ev x _),norm_mul (P.ev x _)]
  exact add_le_add (mul_le_mul h₃ h₂ (norm_nonneg _) hp)
    (mul_le_mul h₁ h₄ (norm_nonneg _) hp)

theorem Carrier.limit (c : Carrier P z a b m) :
    ∀ᵐ x ∂μ, Tendsto (Marker.mean (fun n => d (c.test n) x)) atTop
      (𝓝 (Marker.atoms (Marker.mixed (a x) (b x)) (z x) m)) := by
  filter_upwards [c.bound,c.modes,ae_all_iff.mpr fun n => P.variation (c.test n)] with x h hv h₀
  have he (n : ℕ) := (h₀ n).trans (c.deriv x n)
  simp only [he]
  exact hv.limit (fun n => (h n).2.1) (fun n => (h n).2.2.2)

theorem Carrier.zero (c : Carrier P z a b m)
    (v : s.Variation q W x d) (h : s.Develops q W H) (hx : s.Accepts H x) :
    ∀ᵐ x ∂μ, Marker.atoms (Marker.mixed (a x) (b x)) (z x) m = 0 := by
  have ht : MemLp (fun x => c.B x ^ 2) 2 μ := by simpa using c.finite 1
  exact v.mean_zero h hx c.vanishes (ht.add ht) c.bound_d c.limit

/-- Each offset m uses its own finite pair of Fourier test sequences.
The conclusion is simultaneous on the countable marked set. -/
theorem detect (c : ∀ m, Carrier P z a b m)
    (v : s.Variation q W x d) (h : s.Develops q W H) (hx : s.Accepts H x) :
    ∀ᵐ x ∂μ, ∀ i, a x i * b x i = 0 := by
  filter_upwards [(c 0).modes,ae_all_iff.mpr fun m => (c m).zero v h hx] with y hm hy
  exact Marker.separated hm.sa hm.sb hm.norm hm.injective hy

end Mode
#print axioms Mode.Carrier.zero
#print axioms Mode.detect
end ADM.GraphKinematics
