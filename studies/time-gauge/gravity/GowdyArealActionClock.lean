import GowdyArealActionBase

/-!
# Changing the clock variable from the chart coordinate T to orbit area

The area here is the positive square root of the determinant of the
two-dimensional Killing block of the scaled spacetime metric.
-/
noncomputable section
namespace ADM.Gowdy.ArealAction
open Filter
open scoped Topology
open ArealForm (u E)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 220000

def density (φ : Field) (p : ℝ × ℝ) : ℝ :=
  (u φ p ^ 2 / p.1 + p.1 * dx φ p ^ 2) / 2

theorem density_eq (φ : Field) {p : ℝ × ℝ} (hp : 0 < p.1) :
    density φ p = energy φ p := by
  rw [density,u,energy]
  field_simp

theorem potential_rate {φ γ : Field} (h : Potential φ γ) {p : ℝ × ℝ} (hp : 0 < p.1) :
    dt γ p = density φ p :=
  (h.t p hp).deriv.trans (density_eq φ hp).symm

/-- The actual physical area along the moving path at fixed spatial label x. -/
def clock (l T : ℝ → ℝ) (f g : ℝ → Field) (x b : ℝ) :=
  AxialScale.area (l b) (f b) (g b) (T b,x)

variable {l T : ℝ → ℝ} {f g : ℝ → Field} {a x dl dT df dg dr L : ℝ}

theorem clock_eq (ht : 0 < T a) (hL : 0 < l a) (f g : ℝ → Field) (x : ℝ) :
    clock l T f g x a = l a * T a :=
  AxialScale.area_eq hL _ _ (T a,x) ht

theorem clock_deriv (ht : 0 < T a) (hL : 0 < l a)
    (hl : HasDerivAt l dl a) (hT : HasDerivAt T dT a) (f g : ℝ → Field) (x : ℝ) :
    HasDerivAt (clock l T f g x) (dl * T a + l a * dT) a := by
  apply HasDerivAt.congr_of_eventuallyEq (f := fun b => l b * T b)
  · exact hl.mul hT
  filter_upwards [hl.continuousAt.eventually (lt_mem_nhds hL),
    hT.continuousAt.eventually (lt_mem_nhds ht)] with b hb hb'
  exact clock_eq hb' hb f g x

theorem time_variation (ht : 0 < T a) (hL : 0 < l a)
    (hl : HasDerivAt l dl a) (hT : HasDerivAt T dT a)
    (hr : HasDerivAt (clock l T f g x) dr a) :
    dT = (dr - T a * dl) / l a := by
  rw [hr.unique (clock_deriv ht hL hl hT f g x)]
  field_simp
  ring

theorem moving_potential (ε : ℝ) (ht : 0 < T a) (hL : 0 < l a)
    (hφ : Regular (f a)) (hγ : Regular (g a)) (h : Potential (f a) (g a))
    (hl : HasDerivAt l dl a) (hT : HasDerivAt T dT a)
    (hf : HasDerivAt (fun b => f b (T b,x)) df a)
    (hg : HasDerivAt (fun b => g b (T b,x)) dg a) :
    pull ε l T f g a x + ε * deriv (fun b => l b * g b (T b,x)) a =
      ε * l a * u (f a) (T a,x) * df +
      ε * (g a (T a,x) + u (f a) (T a,x) - 2 - T a * density (f a) (T a,x)) * dl -
      ε * l a * density (f a) (T a,x) * dT := by
  rw [pullback_exact ε ht hL hφ hγ hl hT hf hg,E,potential_rate (p := (T a,x)) h ht]

/-- Changing to the physical clock cancels the E term of the scale coefficient. -/
theorem physical (ε : ℝ) (ht : 0 < T a) (hL : 0 < l a)
    (hφ : Regular (f a)) (hγ : Regular (g a))
    (hl : HasDerivAt l dl a) (hT : HasDerivAt T dT a)
    (hf : HasDerivAt (fun b => f b (T b,x)) df a)
    (hg : HasDerivAt (fun b => g b (T b,x)) dg a)
    (hr : HasDerivAt (clock l T f g x) dr a) :
    pull ε l T f g a x + ε * deriv (fun b => l b * g b (T b,x)) a =
      ε * l a * u (f a) (T a,x) * df +
      ε * (g a (T a,x) + u (f a) (T a,x) - 2) * dl -
      ε * dt (g a) (T a,x) * dr := by
  rw [pullback_exact ε ht hL hφ hγ hl hT hf hg,E,
    hr.unique (clock_deriv ht hL hl hT f g x)]
  dsimp
  ring

theorem physical_potential (ε : ℝ) (ht : 0 < T a) (hL : 0 < l a)
    (hφ : Regular (f a)) (hγ : Regular (g a)) (h : Potential (f a) (g a))
    (hl : HasDerivAt l dl a) (hT : HasDerivAt T dT a)
    (hf : HasDerivAt (fun b => f b (T b,x)) df a)
    (hg : HasDerivAt (fun b => g b (T b,x)) dg a)
    (hr : HasDerivAt (clock l T f g x) dr a) :
    pull ε l T f g a x + ε * deriv (fun b => l b * g b (T b,x)) a =
      ε * l a * u (f a) (T a,x) * df +
      ε * (g a (T a,x) + u (f a) (T a,x) - 2) * dl -
      ε * density (f a) (T a,x) * dr := by
  rw [physical ε ht hL hφ hγ hl hT hf hg hr,potential_rate (p := (T a,x)) h ht]

/-- The physical variation is the derivative of the clock itself. -/
theorem fixed_scale (ε : ℝ) (ht : 0 < T a) (hL : 0 < L)
    (hφ : Regular (f a)) (hγ : Regular (g a)) (h : Potential (f a) (g a))
    (hT : HasDerivAt T dT a) (hf : HasDerivAt (fun b => f b (T b,x)) df a)
    (hg : HasDerivAt (fun b => g b (T b,x)) dg a) :
    pull ε (fun _ => L) T f g a x + ε * deriv (fun b => L * g b (T b,x)) a =
      ε * L * u (f a) (T a,x) * df -
      ε * density (f a) (T a,x) * deriv (clock (fun _ => L) T f g x) a := by
  have hv := clock_deriv ht hL (hasDerivAt_const a L) hT f g x
  rw [hv.deriv]
  simpa only [mul_zero,add_zero] using
    physical_potential ε ht hL hφ hγ h (hasDerivAt_const a L) hT hf hg hv

#print axioms density
#print axioms density_eq
#print axioms potential_rate
#print axioms clock
#print axioms clock_eq
#print axioms clock_deriv
#print axioms time_variation
#print axioms moving_potential
#print axioms physical
#print axioms physical_potential
#print axioms fixed_scale

end ADM.Gowdy.ArealAction
