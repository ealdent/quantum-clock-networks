import SliceCoordinate

/-! # Exact product rule for the quantum hypersurface generators -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : Frame} {S : Finset X} {A : Surface} {F H : Surface → E}
  {Y Z : ℝ → Surface} {U W : Surface → Surface}
  {N M : X → ℝ} {B C : X → X}

open scoped Classical
variable {x : X}

def principalValue (f : Frame) (S : Finset X) (c : ℂ) (U : Surface → Surface)
    (x : X) (l : V →L[ℝ] ℝ) (R : Surface) : ℂ :=
  if Good f S R then c * (l (U R x) : ℂ) else 0

theorem exact_symbol (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hu : Direction f S U) (c : ℂ) (A : Surface) (hx : x ∈ S) (l : V →L[ℝ] ℝ) :
    Symbol.Leibniz (c • derivative E hu) (stable_coord f E A hx l)
      (fun R => principalValue f S c U x l R • (1 : Module.End ℂ E)) := by
  intro R w
  change c • delta f S U (fun D => Symbol.coord id A x l D • w.val D) R =
    Symbol.coord id A x l R • (c • delta f S U w.val R) +
      principalValue f S c U x l R • w.val R
  have hr (D : Surface) : Symbol.coord id A x l D = (reading A x l D : ℂ) := rfl
  by_cases hg : Good f S R
  · have h : Test f S w.val := w.property
    simp only [hr,Complex.coe_smul,delta_at hg,principalValue,if_pos hg,
      vary_coord h hg A hx l (hu.regular hg),smul_add,mul_smul]
    rw [smul_comm c (reading A x l R)]
  simp only [delta_off hg,principalValue,if_neg hg,smul_zero,zero_smul,add_zero]

theorem first_order (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hu : Direction f S U) (c : ℂ) (A : Surface) (hx : x ∈ S) (l : V →L[ℝ] ℝ)
    {p : Surface → ℂ} (hp : Symbol.Stable (domain f S E) p) :
    Symbol.FirstOrder (c • derivative E hu)
      (Symbol.mult (stable_coord f E A hx l)) (Symbol.mult hp) :=
  (exact_symbol E hu c A hx l).first hp
#print axioms exact_symbol
#print axioms first_order

end ADM.Slice
