import RadialClosure
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Curvature dependence permitted by the unaltered radial gradient terms

All statements in this file use the restricted density of `Radial`. They
do not apply to models with additional gravitational gradient couplings.
-/
noncomputable section
namespace Radial

private theorem same_rate {f g : ℝ → ℝ} {d : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (d x) x) (hg : ∀ x, HasDerivAt g (d x) x) (k : ℝ) :
    f k - g k = f 0 - g 0 := by
  have h (x : ℝ) : HasDerivAt (f - g) 0 x := by
    simpa only [sub_self] using (hf x).sub (hg x)
  exact is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt)
    (fun x => (h x).deriv) k 0

/-- Fix r,φ and vary the angular curvature k. The recorded partials of
the three coefficients must be their actual derivatives along this line. -/
structure CurvatureLine (m : ℝ → Model) : Prop where
  fixed : ∀ k, (m k).r = (m 0).r
  kinetic : ∀ k, HasDerivAt (fun x => (m x).A.val) (m k).A.dk k
  gradient : ∀ k, HasDerivAt (fun x => (m x).B.val) (m k).B.dk k
  gravity : ∀ k, HasDerivAt (fun x => (m x).g.val) (m k).g.dk k

/-- With a nondegenerate local scalar, even weak closure at every curvature
forces a common speed coefficient independent of k. The gravitational
coefficient multiplying p is affine in k, even allowing every scalar
coefficient to be chosen as a function of k. -/
theorem affine {m : ℝ → Model} (line : CurvatureLine m) (hr : (m 0).r ≠ 0)
    (ha : ∀ k, (m k).A.val ≠ 0) (weak : ∀ k, Weak (m k)) :
    ∀ k, (m k).A.val = (m 0).A.val ∧ (m k).B.val = (m 0).B.val ∧
      (m k).g.val = (m 0).g.val + (m 0).g.dk * k ∧ Closes (m k) (m 0).g.dk := by
  have nr (k : ℝ) : (m k).r ≠ 0 := by rwa [line.fixed]
  have test (k : ℝ) := (weak_iff (m k) (nr k)).mp (weak k)
  have fits (k : ℝ) := (closure_iff _ _ (nr k) (ha k)).mp (test k)
  have A (k : ℝ) : (m k).A.val = (m 0).A.val := by
    exact is_const_of_deriv_eq_zero (fun x => (line.kinetic x).differentiableAt)
      (fun x => (line.kinetic x).deriv.trans (fits x).kinetic) k 0
  have B (k : ℝ) : (m k).B.val = (m 0).B.val := by
    exact is_const_of_deriv_eq_zero (fun x => (line.gradient x).differentiableAt)
      (fun x => (line.gradient x).deriv.trans (fits x).gradient) k 0
  have same (k : ℝ) : (m k).g.dk = (m 0).g.dk := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hr)
    rw [← (fits 0).matchSpeed, ← A k, ← B k, (fits k).matchSpeed, line.fixed k]
  intro k
  refine ⟨A k, B k, ?_, by rw [← same k]; exact test k⟩
  have e := same_rate line.gravity
    (g := fun x => (m 0).g.dk * x)
    (fun x => by rw [same x]; simpa using (hasDerivAt_id' x).const_mul (m 0).g.dk) k
  linarith

/-- An ordinary scalar with arbitrary potential V and derivative Vf.
Gravity replaces k² by f(k), k by g(k). -/
def minimal (r f g df dg V Vf : ℝ) : Model :=
  ⟨r, ⟨g, 0, dg, 0⟩,
    ⟨-(1 + f) / (2 * r) + r * V, (1 + f) / (2 * r ^ 2) + V, -df / (2 * r), r * Vf⟩,
    ⟨1 / r, -1 / r ^ 2, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨r ^ 3, 3 * r ^ 2, 0, 0⟩⟩

variable {r : ℝ} (f g df dg V Vf β : ℝ)

theorem minimal_vacuum (hr : r ≠ 0) :
    Vacuum (minimal r f g df dg V Vf) β ↔ dg = β ∧ df = 2 * g := by
  rw [vacuum_iff _ _ hr]
  have e : r * g + r ^ 2 * (0 + -df / (2 * r)) = 0 ↔ df = 2 * g := by
    field_simp
    simp [hr]
    constructor <;> intro h <;> linarith
  exact ⟨fun h => ⟨h.speed, e.mp h.radial⟩, fun h => ⟨h.1, e.mpr h.2⟩⟩

theorem minimal_scalar (hr : r ≠ 0) :
    Closes (minimal r f g df dg V Vf) β ↔ dg = β ∧ df = 2 * g ∧ β = 1 := by
  have ha : (minimal r f g df dg V Vf).A.val ≠ 0 := one_div_ne_zero hr
  constructor
  · intro h
    have t := (closure_iff _ _ hr ha).mp h
    have hw := (minimal_vacuum f g df dg V Vf β hr).mp (fun j _ _ => h j)
    refine ⟨hw.1, hw.2, ?_⟩
    have e : 1 / r * r ^ 3 = β * r ^ 2 := t.matchSpeed
    field_simp at e
    linarith
  · rintro ⟨hd, he, rfl⟩
    have vac := (minimal_vacuum f g df dg V Vf 1 hr).mpr ⟨hd,he⟩
    apply compatible_suffices
    refine ⟨(vacuum_iff _ _ hr).mp vac, rfl, rfl, ?_, rfl, rfl, rfl⟩
    change 1 / r * r ^ 3 = 1 * r ^ 2
    field_simp

theorem einstein (k : ℝ) (hr : r ≠ 0) :
    Closes (minimal r (k ^ 2) k (2 * k) 1 V Vf) 1 :=
  (minimal_scalar _ _ _ _ _ _ _ hr).mpr ⟨rfl,rfl,rfl⟩

/-- With f(0)=g(0)=0 an ordinary dynamical scalar leaves exactly the
Einstein curvature terms. No assumption of analyticity or parity. -/
theorem rigidity {F G : ℝ → ℝ} (hr : r ≠ 0)
    (dF : Differentiable ℝ F) (dG : Differentiable ℝ G)
    (f0 : F 0 = 0) (g0 : G 0 = 0)
    (weak : ∀ k, Weak (minimal r (F k) (G k) (deriv F k) (deriv G k) V Vf)) :
    ∀ k, F k = k ^ 2 ∧ G k = k := by
  have h (k : ℝ) :=
    (minimal_scalar _ _ _ _ _ _ _ hr).mp ((weak_iff _ hr).mp (weak k))
  have g' (k : ℝ) : HasDerivAt G 1 k := by
    have e : deriv G k = 1 := (h k).1.trans (h k).2.2
    rw [← e]
    exact (dG k).hasDerivAt
  have ge (k : ℝ) : G k = k := by
    have e := same_rate g' (fun x => hasDerivAt_id' x) k
    simpa [g0, sub_eq_zero] using e
  have f' (k : ℝ) : HasDerivAt F (2 * k) k := by
    have e : deriv F k = 2 * k := (h k).2.1.trans (by rw [ge])
    rw [← e]
    exact (dF k).hasDerivAt
  intro k
  refine ⟨?_, ge k⟩
  have e := same_rate f' (g := fun x => x ^ 2)
    (fun x => by simpa using (hasDerivAt_id' x).fun_pow 2) k
  simpa [f0, sub_eq_zero] using e

#print axioms affine
#print axioms minimal_vacuum
#print axioms minimal_scalar
#print axioms einstein
#print axioms rigidity

end Radial
