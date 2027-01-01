import LatticeQuotientMinimum

/-! A bound on the frozen-angle derivative with the same constant for
all minimizing angles, independent of their stabilizers or velocities. -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Filter Set
open LocalHessian (phase)
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

variable {S : Finset Site} {s c : ℝ}

/-- The full unit-speed characteristic condition. This is pointwise in
time and requires no continuity of the derivative. -/
def UnitCharacteristic (u : Chart S s c) (γ : ℝ → Input S) (t : ℝ) : Prop :=
  DifferentiableAt ℝ γ t ∧ UnitTangent u (γ t) (deriv γ t)

variable {u : Chart S s c} {γ η : ℝ → Input S} {t : ℝ}

theorem UnitCharacteristic.inside (h : UnitCharacteristic u γ t) : Inside s u.t (γ t) :=
  h.2.1

theorem UnitCharacteristic.hasDerivAt (h : UnitCharacteristic u γ t) :
    HasDerivAt γ (deriv γ t) t := h.1.hasDerivAt

theorem UnitCharacteristic.continuousAt (h : UnitCharacteristic u γ t) :
    ContinuousAt γ t := h.1.continuousAt

theorem squareGap_derivative {a : Point} (hγ : UnitCharacteristic u γ t)
    (hη : UnitCharacteristic u η t) (ha : Nearest (γ t) (η t) a)
    (hi : Inside s u.t (act a (η t))) :
    HasDerivAt (fun r => squareGap (γ r) (η r) a)
      (2 * euclidean S (γ t - act a (η t))
        (canonicalField (-4/c) u.H (γ t) - canonicalField (-4/c) u.H (act a (η t)))) t := by
  rw [← ha.cancel hγ.2 hη.2 hi]
  exact euclidean_derivative
    (hγ.hasDerivAt.sub ((act a).hasFDerivAt.comp_hasDerivAt t hη.hasDerivAt))

theorem squareGap_bound {K : ℝ≥0} {W : Set (Input S)} {F : Input S → Input S}
    (hL : LipschitzOnWith K F W) {x y : Input S} {a : Point} (hx : x ∈ W) (hy : act a y ∈ W) :
    |2 * euclidean S (x - act a y) (F x - F (act a y))| ≤
      (2 * ‖euclidean S‖ * (K:ℝ)) * squareGap x y a := by
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),← Real.norm_eq_abs]
  have hb := hL.norm_sub_le hx hy
  have he := (euclidean S).le_opNorm₂ (x - act a y) (F x - F (act a y))
  calc
    _ ≤ 2 * (‖euclidean S‖ * ‖x-act a y‖ * ((K:ℝ) * ‖x-act a y‖)) :=
      mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hb (by positivity)))
        (by norm_num)
    _ = (2 * ‖euclidean S‖ * (K:ℝ)) * ‖x-act a y‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (euclidean_coercive _) (by positivity)

theorem nearest_deriv_bound {a : Point} {K : ℝ≥0} {W : Set (Input S)}
    (hL : LipschitzOnWith K (canonicalField (-4/c) u.H) W)
    (hW : ∀ x ∈ W, Inside s u.t x)
    (hγ : UnitCharacteristic u γ t) (hη : UnitCharacteristic u η t)
    (ha : Nearest (γ t) (η t) a) (hx : γ t ∈ W) (hy : act a (η t) ∈ W) :
    ∃ v : ℝ, HasDerivAt (fun r => squareGap (γ r) (η r) a) v t ∧
      |v| ≤ (2 * ‖euclidean S‖ * (K:ℝ)) * squareGap (γ t) (η t) a :=
  ⟨_,squareGap_derivative hγ hη ha (hW _ hy),squareGap_bound hL hx hy⟩

#print axioms squareGap_derivative
#print axioms nearest_deriv_bound
end ADM.Quantum.LatticeChart
