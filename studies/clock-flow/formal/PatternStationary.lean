import ClockFlow.PatternLift

/-! One static product state. The system and the entire classical
setting-record pair factorize, with a uniform law on either register. -/
noncomputable section
namespace ClockFlow.Schedule
open Matrix Finset Conserving Tag Order Cube
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J D : Type*} [Fintype J] [DecidableEq J]
  {A B U : Finset J} {i : J} {C : Finset J → Prop}
  {x y : Bits J} {a : ℝ}
variable [Fintype I] [DecidableEq I] {w : Bits J → Bits J → ℝ}
  {E : D → Operator I}

def pairWeight (w : Bits J → Bits J → ℝ) (z : Bits J × Bits J) :=
  w z.1 z.2/size J

def frozen (R : Operator I) (w : Bits J → Bits J → ℝ) :=
  Tag.independent R (pairWeight w)

theorem pair_pos (b : balanced w) (z : Bits J × Bits J) : 0<pairWeight w z :=
  div_pos (b.1 _ _) (size_pos _)

theorem pair_left (b : balanced w) (x : Bits J) :
    ∑ y, pairWeight w (x,y)=1/size J := by
  simp only [pairWeight,← sum_div,b.2.1]

theorem pair_right (b : balanced w) (y : Bits J) :
    ∑ x, pairWeight w (x,y)=1/size J := by
  simp only [pairWeight,← sum_div,b.2.2]

theorem pair_total (b : balanced w) : ∑ z, pairWeight w z=1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [pair_left b]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div]
  exact div_self (size_pos J).ne'

theorem frozen_valid {R : Operator I} (r : GroundRelation.density R) (b : balanced w) :
    GroundRelation.density (frozen R w) :=
  product_density r (fun z => (pair_pos b z).le) (pair_total b)

omit [DecidableEq I] in
theorem frozen_commutes {R H : Operator I} (r : Commute H R) (w : Bits J → Bits J → ℝ) :
    Commute (blockDiagonal (fun _ : Bits J × Bits J => H)) (frozen R w) :=
  product_stationary r _

theorem frozen_seen {R : Operator I} (r : GroundRelation.density R) (b : balanced w)
    (x y : Bits J) :
    (trace (frozen R w * flag I (x,y))).re / (∑ z, pairWeight w (x,z)) = w x y := by
  rw [frozen,command_weight r,pair_left b,pairWeight,div_div_div_cancel_right₀ (size_pos J).ne',
    div_one]

end ClockFlow.Schedule
