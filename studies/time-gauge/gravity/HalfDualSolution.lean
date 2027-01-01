import HalfDualSymmetry
import HalfEliminate

/-!
# Intrinsic classification of the actual one-colour half-density dual

The normal equations and the shifts along a single coordinate axis
already determine every algebraic solution. They imply all remaining
spatial and structure equations and force descent to the Fock quotient.
-/
noncomputable section
namespace ADM.Quantum.Half.Dual
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1050000

variable {u : Interaction} {Λ : ℝ} (s : Reference (effective u Λ)) {ℓ : State u Λ}

def Axial (ℓ : State u Λ) : Prop :=
  ∀ f p, ℓ (spatialOp s (Algebraic.axisX f) p) = 0

theorem axial_low (h : Axial s ℓ) {a : L} (ha : Low a) (p : Tests u Λ) :
    ℓ (Weight.insert (Or.inl ha) p) = 0 := by
  apply (half_stable s).null ℓ _ ha p
  intro f x y
  rw [half_axis,half_axis,map_smul,map_smul,h,h,smul_zero,
    inner_zero_left,inner_zero_right,zero_add]

theorem solution_of_axis (hn : Normal s ℓ) (hx : Axial s ℓ) :
    ℓ = ℓ (start _) • point s :=
  solution_of_low s hn (fun ha p => axial_low s hx ha (embedLow _ p))

theorem solution (hn : Normal s ℓ) (hx : Spatial s ℓ) :
    ℓ = ℓ (start _) • point s :=
  solution_of_axis s hn (fun _ => hx _)

theorem joint_iff_axis (ℓ : State u Λ) :
    Joint s ℓ ↔ Normal s ℓ ∧ Axial s ℓ := by
  refine ⟨fun h => ⟨h.1,fun _ => h.2.1 _⟩,?_⟩
  rintro ⟨hn,hx⟩
  exact ((factors_iff s ℓ).mpr ⟨_,solution_of_axis s hn hx⟩).1

theorem joint_iff (ℓ : State u Λ) :
    Joint s ℓ ↔ ∃ c : ℂ, ℓ = c • point s :=
  ⟨fun h => ⟨_,solution s h.1 h.2.1⟩,fun h => ((factors_iff s ℓ).mpr h).1⟩

theorem forced_descent (h : Joint s ℓ) : Descends s ℓ :=
  ((factors_iff s ℓ).mpr ((joint_iff s ℓ).mp h)).2

theorem joint_normalized (h : Joint s ℓ) (e : ℓ (start _) = 1) : ℓ = point s := by
  have f := solution s h.1 h.2.1
  rwa [e,one_smul] at f

theorem positive_iff (ℓ : State u Λ) :
    Joint s ℓ ∧ SquarePositive ℓ ↔ ∃ r : ℝ, 0 ≤ r ∧ ℓ = (r:ℂ) • point s := by
  constructor
  · rintro ⟨h,p⟩
    have pos := p (OrderTest.unit _)
    rw [OrderTest.square,OrderTest.unit_left] at pos
    obtain ⟨r,hr,he⟩ := pos
    refine ⟨r,hr,?_⟩
    rw [← he]
    exact solution s h.1 h.2.1
  · rintro ⟨r,hr,rfl⟩
    refine ⟨(joint_iff s _).mpr ⟨_,rfl⟩,?_⟩
    intro p
    obtain ⟨t,ht,e⟩ := point_positive s p
    refine ⟨r*t,mul_nonneg hr ht,?_⟩
    rw [LinearMap.smul_apply,smul_eq_mul,e,Complex.ofReal_mul]

theorem point_onto : Function.Surjective (point s) := by
  intro c
  exact ⟨c • start _,by rw [map_smul,point_one,smul_eq_mul,mul_one]⟩

theorem rig_hermitian (p q : Tests u Λ) : conj (rig s p q) = rig s q p := by
  rw [rig_apply,rig_apply,map_mul,starRingEnd_self_apply,mul_comm]

theorem rig_normalized : rig s (start _) (start _) = 1 := by
  rw [rig_apply,point_one,map_one,mul_one]

theorem rig_joint (p : Tests u Λ) : Joint s (rig s p) :=
  (joint_iff s _).mpr ⟨_,rfl⟩

theorem rig_norm (p : Tests u Λ) : rig s p p = (‖point s p‖^2 : ℝ) := by
  rw [rig_apply,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem rig_unique (G : Tests u Λ → State u Λ)
    (hs : ∀ p q, conj (G p q) = G q p) (hu : G (start _) (start _) = 1)
    (h : ∀ p, Joint s (G p)) : G = rig s :=
  rig_unique_of_descends s G hs hu (fun p => (h p).1) (fun p => forced_descent s (h p))

#print axioms axial_low
#print axioms solution_of_axis
#print axioms solution
#print axioms joint_iff_axis
#print axioms joint_iff
#print axioms forced_descent
#print axioms joint_normalized
#print axioms positive_iff
#print axioms point_onto
#print axioms rig_hermitian
#print axioms rig_normalized
#print axioms rig_joint
#print axioms rig_norm
#print axioms rig_unique
end ADM.Quantum.Half.Dual
