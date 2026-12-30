import ModularTime.ChiralFrame
import Mathlib.Tactic.Linarith

/-! Reversal is impossible even for an injective map preserving zero
and intertwining the actions of the four projections. -/
namespace ModularTime.Chirality
open Matrix
noncomputable section
abbrev V := Fin 4 → ℂ

theorem no_reversal (W : V → V) (zero : W 0 = 0) (inj : Function.Injective W)
    (a : ∀ x, W (A *ᵥ x) = D *ᵥ W x)
    (d : ∀ x, W (D *ᵥ x) = A *ᵥ W x)
    (b : ∀ x, W (B *ᵥ x) = C *ᵥ W x) : False := by
  have k (x : V) : W (K *ᵥ x) = K *ᵥ W x := by
    rw [← common.1,← mulVec_mulVec,d,a,mulVec_mulVec,common.2,common.1]
  let x : V := ![0,0,1,0]
  have s : W (halfRay *ᵥ x) = W 0 := by
    rw [← answers.1,← mulVec_mulVec,← mulVec_mulVec,k,b,k,
      mulVec_mulVec,mulVec_mulVec,answers.2,zero_mulVec,zero]
  have u := congrFun (inj s) 2
  have e : (halfRay *ᵥ x) (2:Fin 4) = 0+0+1/2*1+0 := by
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_four]
    change (0:ℂ)*0 + 0*0 + 1/2*1 + 0*0 = _
    ring
  rw [e] at u
  norm_num at u

/-- For a cyclic permutation observable, the expectation on the
invariant sector is (1 + 2 Re b)/3. The two unit-trace inputs have
triple products 1/16 and zero. -/
def sector (b : ℝ) := (1+2*b)/3

theorem actual :
    sector ((A*B*D).trace.re / 8) = 3/8 ∧
    sector ((D*C*A).trace.re / 8) = 1/3 := by
  rw [readings.1,readings.2]
  norm_num [sector]

/-- Once a test is averaged over the common basis and complex
conjugation, the difference of its response probabilities depends
on the average of the two one-dimensional sector responses and the
standard-sector response. Both belong to the unit interval. -/
def score (u v : ℝ) :=
  let p := (3:ℝ)/8
  let q := (1:ℝ)/3
  (p*u+(1-p)*v + (1-(q*u+(1-q)*v)))/2

theorem best (u v : ℝ) (hu : u ≤ 1) (hv : 0 ≤ v) :
    score u v ≤ 25/48 ∧ score 1 0 = 25/48 := by
  unfold score
  constructor <;> norm_num
  linarith

end
end ModularTime.Chirality
