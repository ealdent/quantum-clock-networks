import ResponseOrder

/-! # Exact gain and loss of metric differential order in a normal commutator -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

theorem core_preserves (κ : ℝ) (r : R) : Degree 0 (core κ r) := by
  intro a ha
  rw [core,mass,left_add,ha.scalar_null,commute_coeff,zero_add]

theorem cubic_preserves (b : ℝ) (r : R) : Degree 0 (cubic b r) :=
  (Degree.multiplier _).smul _

theorem gravity_comm (a : L) (ha : Geometry a) (r : R) :
    br (gravity r) (mult a) = br (Half.halfK r) (mult a) := by
  rw [gravity,left_sub,ha.scalar_null]
  abel

theorem gravity_first (r : R) {a : L} (ha : Geometry a) : First (br (gravity r) (mult a)) := by
  intro b hb
  exact ⟨-2,_,ha.contract hb r,by rw [gravity_comm a ha,Half.halfK_double]⟩

theorem remnant_second (d : ℝ) (r : R) ⦃a : L⦄ (ha : Geometry a) :
    First (br (remnant d r) (mult a)) := by
  rw [remnant,fourth,left_add,commute_coeff,add_zero]
  exact gravity_first r ha

/-- One insertion of the gravitational kinetic block allows at most
one more insertion of the divergent curvature potential. -/
theorem order_step {n : ℕ} {A : Op} (h : Degree n A) (κ b d : ℝ) (r : R) :
    Degree n (br (core κ r) A) ∧ Degree n (br (cubic b r) A) ∧
    Degree n (br (mult (gradTerm r)) A) ∧
    Degree (n+1) (br (remnant d r) A) ∧
    (n = 0 → br (mult (curve r)) A = 0) := by
  refine ⟨h.preserve (core_preserves κ r),h.preserve (cubic_preserves b r),
    h.preserve (.multiplier _),h.second (remnant_second d r),?_⟩
  rintro rfl
  rw [skew,h (curve_geom r)]
  abel

#print axioms core_preserves
#print axioms gravity_first
#print axioms remnant_second
#print axioms order_step

end ADM.Quantum.Response
