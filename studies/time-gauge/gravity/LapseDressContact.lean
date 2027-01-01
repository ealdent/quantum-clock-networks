import LapseDressPower

/-! # Positive kinetic kernels tested only at the chosen lapse -/
noncomputable section
namespace ADM.LapseShell.Dressing
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

open Wheeler MovingGauge.Horizontal.Kinetic.Bounded

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A D : Ω → R →ₗ[ℝ] ℝ}
  {d : Cap.Density Ω} {κ β : ℝ}
  {T : Ω → R} {l m : R} (P : Patch l m)

open Dual.Split

/-- The chart weight may be unbounded across samples. Only actual diagonal
contacts need be integrable. -/
def mass (x : Torus.State μ F) (T : Ω → R) (f : R) (z : Ω) :=
  avg (f * T z) * ρ x z

def Diagonal (u : Study R (Torus.State μ F)) (T : Ω → R) (l : R) (κ : ℝ) :=
  ∀ p, Integrable (mass u.ψ.val T (l*p*p)) μ ∧
    u.mixed l p ⟨u.F p u.ψ.val,u.keeps p⟩ =
      3/4 * κ * ∫ z, mass u.ψ.val T (l*p*p) z ∂μ

omit [InnerProductSpace ℂ F] in
theorem mass_add (x : Torus.State μ F) (T : Ω → R) (f g : R) :
    mass x T (f+g) = mass x T f + mass x T g := by
  funext z
  rw [Pi.add_apply,mass,mass,mass,add_mul,map_add,add_mul]

theorem tint (h : One.Readout u A) (hl : Diagonal u T l κ) (p : R) :
    realPair (u.velocity l p) (u.F p u.ψ.val) =
      -3/8 * κ * ∫ z, mass u.ψ.val T (l*p*p) z ∂μ := by
  have he := (hl p).2
  rw [mixed h] at he
  linarith only [he]

theorem detected (hx : u.ψ.val ≠ 0) (h : One.Readout u A)
    (hl : Diagonal u T l κ) (hk : κ ≠ 0) (hp : ∀ z y, 0 < eval y (T z)) :
    ∃ b : ℝ, 0 < b ∧ ∀ n, Band.signal (P.probes u) n = b := by
  let f := mass u.ψ.val T (l*P.w*P.w)
  have hi : Integrable f μ := (hl P.w).1
  refine ⟨|(-3/8)*κ * ∫ z, f z ∂μ|,abs_pos.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) hk) ?_),fun n => ?_⟩
  · intro he
    have hz : (∫ z, P.c * f z ∂μ) = 0 := by rw [integral_const_mul,he,mul_zero]
    have hn : ∀ᵐ z ∂μ, 0 ≤ P.c * f z := Eventually.of_forall fun z => by
      dsimp only [f,mass]
      rw [← mul_assoc]
      exact mul_nonneg (P.positive (hp z)).le (sq_nonneg _)
    have ha := (integral_eq_zero_iff_of_nonneg_ae hn (hi.const_mul _)).mp hz
    apply hx
    apply Lp.ext
    filter_upwards [ha,Lp.coeFn_zero F 2 μ] with z h0 h1
    rw [h1,Pi.zero_apply]
    by_contra hv
    have hs : 0 < P.c * f z := by
      dsimp only [f,mass]
      rw [← mul_assoc]
      exact mul_pos (P.positive (hp z)) (sq_pos_of_pos (norm_pos_iff.mpr hv))
    exact hs.ne' h0
  · have he : l*P.C n*P.C n + l*P.S n*P.S n = l*P.w*P.w := by
      simpa only [mul_add,← mul_assoc] using congrArg (l * ·) (P.squares n)
    rw [P.signal,tint h hl,tint h hl,← mul_add,← integral_add (hl _).1 (hl _).1,
      ← Pi.add_def,← mass_add,he]

#print axioms mass_add
#print axioms tint
#print axioms detected

end ADM.LapseShell.Dressing
