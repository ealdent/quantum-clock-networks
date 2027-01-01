import GowdyCauchySymplectic
import GowdyCauchyBessel
import GowdyBackMode
import GowdyUVBound

/-!
# Exact modal projections of the full classical solution

Conservation of the bilinear pairing against two freely chosen test
solutions determines each Fourier coefficient. We never interchange an
infinite mode sum with the field equation, a derivative or an integral.
-/
noncomputable section
namespace ADM.Gowdy.Cauchy
open Set Real Back
set_option maxHeartbeats 800000

variable {d : Data} {s t : ℝ}

def projection (k : ℕ) (θ a : ℝ) (g : ℝ → ℝ) :=
  ∫ x in 0..2*π, harmonic k θ a x * g x

theorem projection_pair (f : Wave) (h : Trace d t f.field) (ht : 0 < t)
    {k : ℕ} (m : Mode (k:ℝ)) (θ a : ℝ) :
    a * pairing f (Back.component m θ) t =
      projection k θ a d.g * m.p t - projection k θ a d.p * m.q t := by
  have hc : Continuous (harmonic k θ a) := by unfold harmonic; fun_prop
  unfold pairing projection
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub
      (((hc.mul d.g2.continuous).mul continuous_const).intervalIntegrable _ _)
      (((hc.mul d.p1.continuous).mul continuous_const).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [density,Back.component,Mode.phi_dt _ _ _ _ ht,Mode.phi,harmonic,← (h x).1,← (h x).2]
  field_simp
  ring

/-- Includes the homogeneous mode k = 0. For positive k a phase
selects any real direction in the two-dimensional eigenspace. -/
theorem projection_flow (h : d.Circle) (hs : 0 < s) (ht : 0 < t)
    (k : ℕ) (θ a : ℝ) :
    let m := UV.start k s (projection k θ a d.g) (projection k θ a d.p)
    projection k θ a (d.flow hs ht).g = m.q t ∧ projection k θ a (d.flow hs ht).p = m.p t := by
  intro m
  have init : m.q s = projection k θ a d.g ∧ m.p s = projection k θ a d.p :=
    UV.start_data _ _ _ hs
  have det (u : Mode (k:ℝ)) :
      projection k θ a (d.flow hs ht).g * u.p t - projection k θ a (d.flow hs ht).p * u.q t =
        m.q t * u.p t - m.p t * u.q t := by
    rw [← projection_pair (Data.toWave h hs) (d.flow_trace hs ht) ht,
      pairing_conserved _ _ hs ht,projection_pair _ (d.solution_initial hs) hs,
      m.wronskian u ht,← m.wronskian u hs, init.1, init.2]
  constructor
  · have e := det (UV.start k t 0 1)
    simpa only [(UV.start_data k 0 1 ht).1,(UV.start_data k 0 1 ht).2,
      mul_one, mul_zero, sub_zero] using e
  · have e := det (UV.start k t 1 0)
    simpa only [(UV.start_data k 1 0 ht).1,(UV.start_data k 1 0 ht).2,
      mul_one,mul_zero,zero_sub,neg_inj] using e

theorem fourier_flow (h : d.Circle) (hs : 0 < s) (ht : 0 < t)
    (θ : ℕ → ℝ) (n : ℕ) :
    let m := UV.start (UV.freq n) s (fourier θ d.g n) (fourier θ d.p n)
    fourier θ (d.flow hs ht).g n = m.q t ∧ fourier θ (d.flow hs ht).p n = m.p t := by
  have e := projection_flow h hs ht (n+1) (θ n) (√π)⁻¹
  rw [Nat.cast_add,Nat.cast_one] at e
  exact e

def scaledQ (d : Data) (s : ℝ) (θ : ℕ → ℝ) (n : ℕ) := √s * fourier θ d.g n
def scaledV (d : Data) (s : ℝ) (θ : ℕ → ℝ) (n : ℕ) :=
  (fourier θ d.p n + fourier θ d.g n / 2) / √s / UV.freq n

/-- The same transfer matrix that sets the covariance of the infinite
Gaussian position laws acts on the classical coefficients. -/
theorem scaled_flow (h : d.Circle) (hs : 0 < s) (ht : 0 < t)
    (θ : ℕ → ℝ) (n : ℕ) :
    scaledQ (d.flow hs ht) t θ n =
      (UV.scaled (UV.freq n) s t).top (scaledQ d s θ n) (scaledV d s θ n) ∧
    scaledV (d.flow hs ht) t θ n =
      (UV.scaled (UV.freq n) s t).bot (scaledQ d s θ n) (scaledV d s θ n) := by
  have a := UV.scaled_action (UV.freq_pos n) hs ht
    (UV.start (UV.freq n) s (fourier θ d.g n) (fourier θ d.p n))
  have e := fourier_flow h hs ht θ n
  have b := UV.start_data (UV.freq n) (fourier θ d.g n) (fourier θ d.p n) hs
  simpa only [UV.y, UV.v, UV.momentum, ← e.1, ← e.2, b.1,b.2,scaledQ,scaledV] using a

#print axioms projection_pair
#print axioms projection_flow
#print axioms fourier_flow
#print axioms scaled_flow
end ADM.Gowdy.Cauchy
