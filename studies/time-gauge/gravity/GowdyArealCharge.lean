import GowdyArealChargePair

/-! # The null directions of the pairing restricted to the linearized charge level

Here tangent means vanishing first variation. In particular this is the
linearized zero-charge condition when the background momentum is zero.
There is no assumption that every such direction integrates to a curve
inside that level. The exact affine remainder records the distinction.
-/
noncomputable section
namespace ADM.Gowdy.ArealCharge
open Cauchy Real Filter Set
open scoped ContDiff Topology ENat
set_option maxHeartbeats 920000
set_option maxRecDepth 2600

def Tangent (d h : Data) : Prop :=
  Smooth h ∧ HasDerivAt (fun t => (line d h t).momentum) 0 0

def Kernel (d v : Data) : Prop :=
  Tangent d v ∧ ∀ h : Data, Tangent d h → Data.omega v h = 0

variable {d h v z : Data}

theorem tangent_polar : Tangent d h ↔ Smooth h ∧ Data.polar d h = 0 := by
  constructor
  · rintro ⟨hh,he⟩
    exact ⟨hh, (momentum_polar d h).unique he⟩
  rintro ⟨hh,he⟩
  exact ⟨hh, he ▸ momentum_polar d h⟩

theorem tangent_iff (hd : Smooth d) :
    Tangent d h ↔ Smooth h ∧ Data.omega (generator d hd) h = 0 := by
  rw [tangent_polar]
  exact and_congr_right fun hh => by rw [generator_pair hd hh.circle]

theorem generator_tangent (hd : Smooth d) : Tangent d (generator d hd) :=
  (tangent_iff hd).mpr ⟨smooth_generator hd, omega_self _⟩

/-- The annihilator of a single functional is handled without choosing an
inverse symplectic form or assuming that functional is nonzero. -/
theorem annihilator (hv : Smooth v) (hz : Smooth z)
    (h : ∀ e : Data, Smooth e → Data.omega z e = 0 → Data.omega v e = 0) :
    ∃ a : ℝ, v = scale a z := by
  by_cases he : ∀ e : Data, Smooth e → Data.omega z e = 0
  · refine ⟨0, eq_scale_of_pairing hv hz 0 ?_⟩
    intro e hs
    rw [zero_mul]
    exact h e hs (he e hs)
  push Not at he
  obtain ⟨w,hw,hwz⟩ := he
  refine ⟨Data.omega v w / Data.omega z w, eq_scale_of_pairing hv hz _ ?_⟩
  intro e hs
  let a := -(Data.omega z e) / Data.omega z w
  have hk : Data.omega z (line e w a) = 0 := by
    rw [omega_line_right]
    unfold a
    rw [div_mul_cancel₀ _ hwz, add_neg_cancel]
  have hh := h _ (hs.affine hw a) hk
  rw [omega_line_right] at hh
  unfold a at hh
  field_simp at hh ⊢
  linarith only [hh]

/-- At every charge level, the radical is exactly the span of the
infinitesimal common spatial translation. -/
theorem kernel_iff (hd : Smooth d) :
    Kernel d v ↔ ∃ a : ℝ, v = scale a (generator d hd) := by
  constructor
  · rintro ⟨hv,ha⟩
    exact annihilator hv.1 (smooth_generator hd)
      (fun e hs he => ha e ((tangent_iff hd).mpr ⟨hs,he⟩))
  rintro ⟨a,rfl⟩
  constructor
  · refine (tangent_iff hd).mpr ⟨(smooth_generator hd).scaled a,?_⟩
    rw [omega_flip, omega_scale, omega_self, mul_zero, neg_zero]
  intro e he
  rw [omega_scale, ((tangent_iff hd).mp he).2, mul_zero]

theorem generator_zero_iff (hd : Smooth d) :
    generator d hd = zero ↔
      (∀ x, d.g x = d.g 0) ∧ (∀ x, d.p x = d.p 0) := by
  constructor
  · intro hg
    have h₁ : ∀ x, deriv d.g x = 0 := fun x => congrArg (fun w : Data => w.g x) hg
    have h₂ : ∀ x, deriv d.p x = 0 := fun x => congrArg (fun w : Data => w.p x) hg
    exact ⟨fun x => is_const_of_deriv_eq_zero (d.g2.differentiable (by norm_num)) h₁ x 0,
      fun x => is_const_of_deriv_eq_zero (d.p1.differentiable le_rfl) h₂ x 0⟩
  rintro ⟨hg,hp⟩
  apply Data.ext
  · intro x
    change deriv d.g x = 0
    rw [show d.g = fun _ => d.g 0 from funext hg, deriv_const]
  intro x
  change deriv d.p x = 0
  rw [show d.p = fun _ => d.p 0 from funext hp, deriv_const]

/-- At a stationary datum the tangent condition is vacuous and the
restricted pairing remains nondegenerate. -/
theorem stationary (hd : Smooth d) (hz : generator d hd = zero) (v : Data) :
    (Tangent d v ↔ Smooth v) ∧ (Kernel d v ↔ v = zero) := by
  have hω : Data.omega zero v = 0 := by simp [Data.omega, zero]
  rw [tangent_iff hd, kernel_iff hd, hz, hω]
  have he (a : ℝ) : scale a zero = zero :=
    Data.ext (fun _ => mul_zero a) (fun _ => mul_zero a)
  simp [he]

theorem zero_level_line (hz : d.momentum = 0) (hv : Tangent d v) (t : ℝ) :
    (line d v t).momentum = t^2 * v.momentum := by
  rw [momentum_line, hz, (tangent_polar.mp hv).2, mul_zero, add_zero, zero_add]

theorem zero_level_line_iff (hz : d.momentum = 0) (hv : Tangent d v) {t : ℝ} (ht : t ≠ 0) :
    (line d v t).momentum = 0 ↔ v.momentum = 0 := by
  rw [zero_level_line hz hv, mul_eq_zero, or_iff_right (pow_ne_zero _ ht)]

#print axioms Tangent
#print axioms Kernel
#print axioms tangent_polar
#print axioms tangent_iff
#print axioms generator_tangent
#print axioms annihilator
#print axioms kernel_iff
#print axioms generator_zero_iff
#print axioms stationary
#print axioms zero_level_line
#print axioms zero_level_line_iff
end ADM.Gowdy.ArealCharge
