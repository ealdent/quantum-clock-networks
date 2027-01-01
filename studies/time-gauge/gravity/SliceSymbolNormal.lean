import SliceSymbolBase
import Mathlib.Tactic.Ring

/-! # Two-coordinate tests of first-order embedding operators -/
noncomputable section
namespace ADM.Slice.Symbol

open Module

variable {D E : Type*} [AddCommGroup D] [Module ℂ D] [AddCommGroup E] [Module ℂ E]
variable {ev : D →ₗ[ℂ] E} {P Q H K : End ℂ D} {A B C F : End ℂ E}
variable {h : ℝ} {N M : X → ℝ} {x y : X}

/-- Principal coefficient for a lapse at a point, in the convention
`H[N] = -i h (L_{N n} + B_N)`. -/
def coefficient (h : ℝ) (N : X → ℝ) (x : X) (A : End ℂ E) : End ℂ E :=
  (-Complex.I * (h : ℂ) * (N x : ℂ)) • A

/-- Two coordinate symbols at one fixed surface. -/
abbrev Normal (ev : D →ₗ[ℂ] E) (H P Q : End ℂ D) (h : ℝ) (N : X → ℝ)
    (x y : X) (A B : End ℂ E) : Prop :=
  Principal ev H P Q (coefficient h N x A) (coefficient h N y B)

/-- The only lapse dependence of the mixed-symbol test. -/
def det (N M : X → ℝ) (x y : X) := N x * M y - M x * N y

theorem br_smul (a b : ℂ) (A B : End ℂ E) :
    br (a • A) (b • B) = (a*b) • br A B := by
  ext u
  simp only [br_apply, LinearMap.smul_apply, map_smul, smul_smul, smul_sub]
  rw [mul_comm b a]

theorem normal_symbol (h : ℝ) (N M : X → ℝ) (x y : X) (A B : End ℂ E) :
    br (coefficient h N x A) (coefficient h M y B) +
    br (coefficient h N y B) (coefficient h M x A) =
      (-((h : ℂ)^2) * (det N M x y : ℂ)) • br A B := by
  have hba : br B A = -br A B := by rw [br, br, neg_sub]
  unfold coefficient
  rw [br_smul, br_smul, hba, smul_neg, ← sub_eq_add_neg, ← sub_smul]
  congr 1
  rw [det, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
  calc
    _ = Complex.I^2 * (h : ℂ)^2 * ((N x : ℂ) * M y - (M x : ℂ) * N y) := by ring
    _ = _ := by rw [Complex.I_sq, neg_one_mul]

/-- The uncentered version applies directly to a first-order closure test. -/
theorem two_point_bracket (hH : Normal ev H P Q h N x y A B)
    (hK : Normal ev K P Q h M x y A B) (w : D) :
    ev (br (br (br H K) P) Q w) =
      (-((h : ℂ)^2) * (det N M x y : ℂ)) • br A B (ev w) := by
  rw [mixed hH hK, normal_symbol, LinearMap.smul_apply]

/-- Equation (3) on a section multiplied by two centered evaluation coordinates. -/
theorem two_point (hp : Centered ev P) (hq : Centered ev Q)
    (hH : Normal ev H P Q h N x y A B) (hK : Normal ev K P Q h M x y A B) (w : D) :
    ev (br H K (P (Q w))) =
      (-((h : ℂ)^2) * (det N M x y : ℂ)) • br A B (ev w) := by
  rw [← centered_test hp hq, two_point_bracket hH hK]

/-- A single equality on a double-zero test suffices for this fiber vector. -/
theorem forces_test (hh : h ≠ 0) (hd : det N M x y ≠ 0)
    (hp : Centered ev P) (hq : Centered ev Q)
    (hH : Normal ev H P Q h N x y A B) (hK : Normal ev K P Q h M x y A B)
    (w : D) (hw : ev (br H K (P (Q w))) = 0) :
    A (B (ev w)) = B (A (ev w)) := by
  rw [two_point hp hq hH hK] at hw
  have hn : -((h : ℂ)^2) * (det N M x y : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh)))
      (Complex.ofReal_ne_zero.mpr hd)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hw).resolve_left hn)

theorem forces_at (hh : h ≠ 0) (hd : det N M x y ≠ 0)
    (hH : Normal ev H P Q h N x y A B) (hK : Normal ev K P Q h M x y A B)
    (hHK : FirstOrder (br H K) P Q) (w : D) :
    A (B (ev w)) = B (A (ev w)) := by
  have he := two_point_bracket hH hK w
  unfold FirstOrder at hHK
  rw [hHK, LinearMap.zero_apply, map_zero] at he
  have hn : -((h : ℂ)^2) * (det N M x y : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh)))
      (Complex.ofReal_ne_zero.mpr hd)
  exact sub_eq_zero.mp ((smul_eq_zero.mp he.symm).resolve_left hn)

theorem forces (hh : h ≠ 0) (hd : det N M x y ≠ 0)
    (hH : Normal ev H P Q h N x y A B) (hK : Normal ev K P Q h M x y A B)
    (hHK : FirstOrder (br H K) P Q) (hev : Function.Surjective ev) :
    A * B = B * A := by
  ext u
  obtain ⟨w, rfl⟩ := hev u
  exact forces_at hh hd hH hK hHK w

/-- For bounded normal coefficients a dense set of fiber vectors is enough. -/
theorem forces_dense {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {e : D →ₗ[ℂ] G} {a b : G →L[ℂ] G} (hh : h ≠ 0) (hd : det N M x y ≠ 0)
    (hH : Normal e H P Q h N x y a.toLinearMap b.toLinearMap)
    (hK : Normal e K P Q h M x y a.toLinearMap b.toLinearMap)
    (hHK : FirstOrder (br H K) P Q) (hev : DenseRange e) :
    a * b = b * a := by
  have heq : (fun u => a (b u)) = (fun u => b (a u)) :=
    hev.equalizer (a.continuous.comp b.continuous) (b.continuous.comp a.continuous)
      (funext fun w => forces_at hh hd hH hK hHK w)
  ext u
  exact congrFun heq u

#print axioms two_point
#print axioms forces_test
#print axioms forces
#print axioms forces_dense
end ADM.Slice.Symbol
