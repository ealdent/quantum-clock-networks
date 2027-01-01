import SliceFamilyEinstein

/-! # Pointwise metric and inverse on the common patch as translated signals -/
noncomputable section
namespace ADM.Slice.Family
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1300000
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion.Moving (Segment)
open Einstein (segmentFrame segment_jet)

variable {s c a T ε t r : ℝ} {u : Atlas s c} {γ : ℝ → Quantum.TorusAtlas.State}
variable (b : Gauge u) (q : Segment u a T ε γ) (hT : 0 < T)

open Pair

/-- Scalar covariant and contravariant coefficients before translation. -/
def cov (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State) (T : ℝ)
    (x : X) (i j : TiltIndex) (r : ℝ) : ℝ := Fiber.covSignal b γ T x i j (cut T r)

def dual (b : Gauge u) (q : Segment u a T ε γ) (x : X) (i j : TiltIndex) (r : ℝ) : ℝ :=
  Fiber.invSignal b q x i j (cut T r)

include q hT in
theorem cov_cont (x : X) (i j : TiltIndex) : Continuous (cov b γ T x i j) :=
  (Fiber.cov_cont b q x i j).comp (cut_smooth hT).continuous

include hT in
theorem dual_cont (x : X) (i j : TiltIndex) : Continuous (dual b q x i j) :=
  (Fiber.inv_cont b q x i j).comp (cut_smooth hT).continuous

include q in
theorem cov_bound (x : X) (i j : TiltIndex) : ∃ C : ℝ, ∀ r, |cov b γ T x i j r| ≤ C := by
  obtain ⟨C,h⟩ := Fiber.cov_bound b q x i j
  exact ⟨C, fun r => h (cut T r)⟩

theorem dual_bound (x : X) (i j : TiltIndex) : ∃ C : ℝ, ∀ r, |dual b q x i j r| ≤ C := by
  obtain ⟨C,h⟩ := Fiber.inv_bound b q x i j
  exact ⟨C, fun r => h (cut T r)⟩

/-- Actual restricted-frame coefficients, with no shift inserted in the event. -/
def lower (x : X) : Fiber.Coeff := fun t η i j =>
  (commonFrame b q hT (parameter hT η)).g (t,x) (tiltAxis i) (tiltAxis j)

def upper (x : X) : Fiber.Coeff := fun t η i j =>
  Dual.scalar (commonFrame b q hT (parameter hT η)) (t,x) (tiltAxis i) (tiltAxis j)

theorem lower_eval (x : X) (t η : ℝ) (i j : TiltIndex) :
    lower b q hT x t η i j = cov b γ T x i j (t + index T η) := by
  rw [lower,common_g,cov,Fiber.covSignal,Fiber.clipped_eq (cut_bound hT _)]
  rfl

theorem upper_eval (x : X) (t η : ℝ) (i j : TiltIndex) :
    upper b q hT x t η i j = dual b q x i j (t + index T η) := by
  rw [upper,common_scalar,dual,Fiber.invSignal_eq b q x i j (cut_bound hT _)]
  rfl

theorem lower_bounds (x : X) : Fiber.Bounds (lower b q hT x) where
  cont t i j := by
    simp_rw [lower_eval]
    exact (cov_cont b q hT x i j).comp (continuous_const.add (index_continuous T))
  bound t i j := by
    obtain ⟨C,h⟩ := cov_bound b q x i j
    exact ⟨C, fun η => by rw [lower_eval]; exact h _⟩

theorem upper_bounds (x : X) : Fiber.Bounds (upper b q hT x) where
  cont t i j := by
    simp_rw [upper_eval]
    exact (dual_cont b q hT x i j).comp (continuous_const.add (index_continuous T))
  bound t i j := by
    obtain ⟨C,h⟩ := dual_bound b q x i j
    exact ⟨C, fun η => by rw [upper_eval]; exact h _⟩

theorem dual_at (x : X) (t : ℝ) :
    Fiber.DualAt (upper b q hT x) (lower b q hT x) t :=
  ⟨fun η i j => Dual.scalar_symm (commonFrame b q hT (parameter hT η)) (t,x) (tiltAxis i) (tiltAxis j),
    fun η => Dual.scalar_left (common_covered b q hT (parameter hT η) (t,x)),
    fun η => Dual.scalar_right (common_covered b q hT (parameter hT η) (t,x))⟩

theorem lower_shift (x : X) (ht : |t| ≤ T/2) (i j : TiltIndex) (η : ℝ) :
    lower b q hT x t η i j = cov b γ T x i j (η+t) := by
  rw [lower_eval,cov,cov,cut_index hT ht, add_comm t η]

theorem upper_shift (x : X) (ht : |t| ≤ T/2) (i j : TiltIndex) (η : ℝ) :
    upper b q hT x t η i j = dual b q x i j (η+t) := by
  rw [upper_eval,dual,dual,cut_index hT ht, add_comm t η]

theorem normal_shift (x : X) (ht : |t| ≤ T/2) (η : ℝ) :
    (commonFrame b q hT (parameter hT η)).n (jet (horizontal t) x) =
      (segmentFrame b q).n (jet (horizontal (cut T (η+t))) x) := by
  change (segmentFrame b q).n (atJet (cut T) (index T η) (jet (horizontal t) x)) = _
  rw [atJet_horizontal,cut_index hT ht,add_comm t η]

theorem up_shift (x : X) (ht : |t| ≤ T/2) (η : ℝ) :
    (commonFrame b q hT (parameter hT η)).up (jet (horizontal t) x) =
      (segmentFrame b q).up (jet (horizontal (cut T (η+t))) x) := by
  change (segmentFrame b q).up (atJet (cut T) (index T η) (jet (horizontal t) x)) = _
  rw [atJet_horizontal,cut_index hT ht,add_comm t η]

#print axioms lower_bounds
#print axioms upper_bounds
#print axioms dual_at
#print axioms lower_shift
#print axioms upper_shift
#print axioms normal_shift
#print axioms up_shift

end ADM.Slice.Family
