import ClockFlow.RecoverHeat
import ClockFlow.Strip

/-! Equality of two translated algebras for a single square.
M is a point of the space of algebras with an action by the group G
of unitaries fixing the state vector. -/
noncomputable section
namespace ClockFlow.Heat
open NormedSpace
variable {R : Type*} [NormedRing R] [StarRing R] [CStarRing R]
    [NormedAlgebra ℂ R] [StarModule ℂ R] [CompleteSpace R] {A B T X : R}

variable {G L : Type*} [Group G] [MulAction G L] {M : L} {U V D : ℝ → G}

/-- D is the common dilation group, with the parameter rescaled to rapidity. -/
structure Boost (M : L) (U V D : ℝ → G) : Prop where
  natural : ∀ g : G, g • M = M → ∀ x, Commute (D x) g
  pos : ∀ x, D x*U 1 = U (Real.exp x)*D x
  neg : ∀ x, D x*V 1 = V (Real.exp (-x))*D x

def mismatch (U V : ℝ → G) := (V 1*U 1)⁻¹*(U 1*V 1)

theorem Boost.ray (d : Boost M U V D) (h : U 1 • V 1 • M = V 1 • U 1 • M) (x : ℝ) :
    U (Real.exp x)*V (Real.exp (-x)) =
      V (Real.exp (-x))*U (Real.exp x)*mismatch U V := by
  have g : mismatch U V • M = M := by
    unfold mismatch
    rw [mul_smul, mul_smul (U 1), h, ← mul_smul (V 1), inv_smul_smul]
  have n : U 1*V 1 = V 1*U 1*mismatch U V := (mul_inv_cancel_left _ _).symm
  have w (X Y Z W : G) (p : D x*X=Z*D x) (q : D x*Y=W*D x) :
      D x*(X*Y)=Z*W*D x := by rw [← mul_assoc,p,mul_assoc,q,mul_assoc]
  apply mul_right_cancel (b := D x)
  rw [← w _ _ _ _ (d.pos x) (d.neg x),n,← mul_assoc,w _ _ _ _ (d.neg x) (d.pos x),
    mul_assoc,(d.natural _ g x).eq]
  simp only [mul_assoc]

/-- Scalar spectral input for bounded products in the positive-energy
strip. The evaluations are weak matrix elements, not operator-norm
limits at the boundary. -/
structure StripData (ρ : G →* R) (A B : R) (U V : ℝ → G) (φ : R → ℂ) (X : G) where
  F : ℂ → ℂ
  cont : Continuous F
  diff : DifferentiableOn ℂ F (Edge.band Real.pi)
  low : ∀ z : ℂ, z.im ≤ 0 →
    F z = φ (ρ (U (Real.exp z.re)*V (Real.exp (-z.re)))) -
      φ (ρ (V (Real.exp (-z.re))*U (Real.exp z.re)*X))
  middle : F (↑(Real.pi/2)*Complex.I) = φ (A*B) - φ (B*A*ρ X)

omit [StarRing R] [CStarRing R] [NormedAlgebra ℂ R] [StarModule ℂ R] [CompleteSpace R] in
theorem continue_ray {ρ : G →* R} {φ : R → ℂ}
    (d : Boost M U V D) (h : U 1 • V 1 • M = V 1 • U 1 • M)
    (r : StripData ρ A B U V φ (mismatch U V)) :
    φ (A*B) = φ (B*A*ρ (mismatch U V)) := by
  have a : Edge.Boundary 0 Real.pi r.F := by
    refine ⟨r.cont,r.diff,?_⟩
    intro z _ l
    rw [r.low z l,d.ray h,sub_self]
  have k : ↑(Real.pi/2)*Complex.I ∈ Edge.band Real.pi := by
    constructor <;> simp <;> linarith [Real.pi_pos]
  have e : r.F (↑(Real.pi/2)*Complex.I) = 0 := a.interior Real.pi_pos k
  rw [r.middle] at e
  exact sub_eq_zero.mp e

variable {K J : Set ℂ} [CompactSpace K] [CompactSpace J]

theorem one_square (ρ : G →* R) (inj : Function.Injective ρ) (un : ∀ g, ρ g*star (ρ g) = 1)
    (d : Boost M U V D) (u : Spectrum K (A*A) (ρ ∘ U)) (v : Spectrum J (B*B) (ρ ∘ V))
    (a : star A = A) (b : star B = B)
    (separate : ∀ x y : R, x ≠ y →
      ∃ φ, φ x ≠ φ y ∧ Nonempty (StripData ρ A B U V φ (mismatch U V))) :
    U 1 • V 1 • M = V 1 • U 1 • M ↔ ∀ s t, Commute (U s) (V t) := by
  constructor
  · intro h s t
    have k : A*B=B*A*ρ (mismatch U V) := by
      by_contra p
      obtain ⟨φ,r,⟨w⟩⟩ := separate _ _ p
      exact r (continue_ray d h w)
    suffices U s*V t = V t*U s from this
    apply inj
    rw [map_mul,map_mul]
    exact square_test u v a b (un _) k s t
  · intro h
    rw [← mul_smul,← mul_smul,(h _ _).eq]

end ClockFlow.Heat
