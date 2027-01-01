import RadialTTBase

/-! # A conserved pairing and the full space of radial solutions -/
noncomputable section
namespace ADM.Quantum.HJ.RadialTT
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

variable {k r a b : ℝ}

variable {f g : ℝ → ℝ}

def flux (f g : ℝ → ℝ) (r : ℝ) := determinant f g r / r^2

theorem Solves.flux_rate (hf : Solves k f) (hg : Solves k g) (hr : 0 < r) :
    HasDerivAt (flux f g) 0 r := by
  have hf₁ := (hf.vel r hr).hasDerivAt
  have hf₂ := (hf.acc r hr).hasDerivAt
  have hg₁ := (hg.vel r hr).hasDerivAt
  have hg₂ := (hg.acc r hr).hasDerivAt
  have e := ((hf₁.mul hg₂).sub (hf₂.mul hg₁)).div ((hasDerivAt_id' r).pow 2)
    (pow_ne_zero 2 hr.ne')
  convert e using 1
  simp only [Pi.pow_apply,Pi.sub_apply,Pi.mul_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  rw [eq_div_iff (by positivity)]
  linear_combination (r * g r) * hf.eq r hr - (r * f r) * hg.eq r hr

theorem Solves.flux_eq (hf : Solves k f) (hg : Solves k g) (hr : 0 < r) :
    flux f g r = flux f g 1 :=
  isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (show DifferentiableOn ℝ (flux f g) (Ioi 0) from
      fun _ hx => (hf.flux_rate hg hx).differentiableAt.differentiableWithinAt)
    (fun _ hx => (hf.flux_rate hg hx).deriv) hr (show (0:ℝ) < 1 from one_pos)

theorem expansion (hk : 0 < k) (hf : Solves k f) :
    ∃ A B : ℝ, ∀ r, 0 < r → f r = A*U k r + B*U (-k) r := by
  refine ⟨flux f (U (-k)) 1 / (-2*k^3),flux (U k) f 1 / (-2*k^3),fun r hr => ?_⟩
  rw [← hf.flux_eq (reverse k) hr,← (solves k).flux_eq hf hr,flux,flux]
  have e := wronskian k r
  unfold determinant at *
  field_simp
  linear_combination f r * e

#print axioms Solves.flux_eq
#print axioms expansion

end ADM.Quantum.HJ.RadialTT
