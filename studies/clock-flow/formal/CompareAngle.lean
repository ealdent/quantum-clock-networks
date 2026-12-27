import ClockFlow.CompareMoment

/-! An exact angular bound for binary validation. Both false-positive
and false-negative cases contribute to the same average error. -/
noncomputable section
namespace ClockFlow.Recall
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {A B X Y M N R S F E : Operator I} {K G T W : L → Operator I}
variable {J K₀ T₀ G₀ : Bool → Operator I}

def widthAt (e : ℝ) := 2*Real.sqrt e*Real.sqrt (1-e)
def separation (e f : ℝ) := Real.sqrt e*Real.sqrt (1-f)+Real.sqrt f*Real.sqrt (1-e)

variable {a b c d e f x y : ℝ}

theorem width_sq (h : e ∈ Set.Icc (0:ℝ) 1) : widthAt e^2=1-(1-2*e)^2 := by
  rw [widthAt,mul_pow,mul_pow,Real.sq_sqrt h.1,Real.sq_sqrt (sub_nonneg.mpr h.2)]
  ring

theorem spread (h : e ∈ Set.Icc (0:ℝ) 1) (k : f ∈ Set.Icc (0:ℝ) 1) :
    ((1-2*e)-(1-2*f))^2+(widthAt e+widthAt f)^2=(2*separation e f)^2 := by
  have u := Real.sq_sqrt h.1
  have v := Real.sq_sqrt k.1
  have x := Real.sq_sqrt (sub_nonneg.mpr h.2)
  have y := Real.sq_sqrt (sub_nonneg.mpr k.2)
  unfold widthAt separation
  ring_nf
  rw [u,v,x,y]
  ring

theorem difference_angle (h : e ∈ Set.Icc (0:ℝ) 1) (k : f ∈ Set.Icc (0:ℝ) 1)
    (q : 0 ≤ 1-c^2)
    (l : (x-(1-2*e)*c)^2 ≤ (1-(1-2*e)^2)*(1-c^2))
    (r : (y-(1-2*f)*c)^2 ≤ (1-(1-2*f)^2)*(1-c^2)) :
    x-y ≤ 2*separation e f := by
  let t := Real.sqrt (1-c^2)
  have z : t^2=1-c^2 := Real.sq_sqrt q
  have b {p d : ℝ} (g : p ∈ Set.Icc (0:ℝ) 1)
      (a : (d-(1-2*p)*c)^2 ≤ (1-(1-2*p)^2)*(1-c^2)) :
      |d-(1-2*p)*c| ≤ widthAt p*t := by
    rw [← width_sq g,← z,← mul_pow] at a
    exact abs_le_of_sq_le_sq a (by unfold widthAt t; positivity)
  have v := (abs_le.mp (b h l)).2
  have u := (abs_le.mp (b k r)).1
  let a := (1-2*e)-(1-2*f)
  let p := widthAt e+widthAt f
  have j : (a*c+p*t)^2 ≤ (2*separation e f)^2 := by
    rw [← spread h k]
    change _ ≤ a^2+p^2
    nlinarith only [sq_nonneg (a*t-p*c),congrArg (fun r => (a^2+p^2)*r) z]
  have d := le_of_sq_le_sq j (by unfold separation; positivity)
  unfold a p at d
  linarith

end ClockFlow.Recall
