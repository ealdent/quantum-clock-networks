import LapseMatchNextCarrier

/-! # Finite local derivative channels cancel the scalar normal skew form -/
noncomputable section
namespace ADM.LapseShell.Dual.Split
open Filter Set Torus TorusSpace Phase Quantum MeasureTheory Finset
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500


namespace Example
section
variable {B : Type} [CommRing B] [Algebra ℝ B] {ι : Type} [Fintype ι]

/-- Gram form from all ordered differences, each scaled by 1/√2. -/
def extra (x y : ι → B) := half B * ∑ i, ∑ j, (x i - x j) * (y i - y j)

omit [Algebra ℝ B] in
theorem difference_sum (x y : ι → B) :
    ∑ i, ∑ j, (x i - x j) * (y i - y j) =
      2 * ((Fintype.card ι : B) * (∑ i, x i * y i) - (∑ i, x i) * (∑ i, y i)) := by
  have h (i : ι) :
      ∑ j, (x i - x j) * (y i - y j) =
        (Fintype.card ι : B) * (x i * y i) - x i * ∑ j, y j -
        (∑ j, x j) * y i + ∑ j, x j * y j := by
    simp only [sub_mul,mul_sub,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,← sum_mul]
    ring
  simp only [h,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,← sum_mul]
  ring

theorem complete (x y : ι → B) :
    (∑ i, x i) * (∑ i, y i) + extra x y =
      (Fintype.card ι : B) * ∑ i, x i * y i := by
  rw [extra,difference_sum,← mul_assoc,mul_comm (half B) 2,two_half,one_mul]
  ring

/-- Identical derivative orders on the two lapse legs and on the two
position legs make this symmetric under the exchange of lapses. -/
theorem exchange (a b p q : ι → B) :
    (∑ i, a i * p i) * (∑ i, b i * q i) + extra (a*p) (b*q) =
      (∑ i, b i * p i) * (∑ i, a i * q i) + extra (b*p) (a*q) := by
  have hl := complete (a*p) (b*q)
  have hr := complete (b*p) (a*q)
  simp only [Pi.mul_apply] at hl hr
  rw [hl,hr]
  congr 1
  exact sum_congr rfl fun _ _ => by ring
end

/-- A finite product-rule expansion of a differential operator. -/
structure Terms (T : R → R) where
  index : Type
  [finite : Fintype index]
  left : R → index → R
  right : R → index → R
  expand (n p : R) : T (n*p) = ∑ i, left n i * right p i

attribute [instance] Terms.finite
variable {T U : R → R}

def base : Terms id where
  index := Unit
  left n _ := n
  right p _ := p
  expand n p := by simp

def Terms.sub (f : Terms T) (g : Terms U) : Terms (fun p => T p - U p) where
  index := f.index ⊕ g.index
  left n := Sum.elim (f.left n) (-g.left n)
  right p := Sum.elim (f.right p) (g.right p)
  expand n p := by
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,f.expand,g.expand,sub_eq_add_neg]
    rw [← sum_neg_distrib]
    congr 1
    exact sum_congr rfl fun _ _ => (_root_.neg_mul _ _).symm

def Terms.diff (f : Terms T) (i : Fin 3) : Terms (fun p => chart.d i (T p)) where
  index := f.index ⊕ f.index
  left n := Sum.elim (f.left n) (fun j => chart.d i (f.left n j))
  right p := Sum.elim (fun j => chart.d i (f.right p j)) (f.right p)
  expand n p := by
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,f.expand,map_sum,
      Derivation.leibniz,smul_eq_mul,sum_add_distrib]
    congr 1
    exact sum_congr rfl fun _ _ => mul_comm _ _

/-- The positive Fourier multiplier with symbol 1+|k|². -/
def screen (p : R) :=
  p - chart.d 0 (chart.d 0 p) - chart.d 1 (chart.d 1 p) - chart.d 2 (chart.d 2 p)

def Terms.step (f : Terms T) : Terms (fun p => screen (T p)) :=
  ((f.sub ((f.diff 0).diff 0)).sub ((f.diff 1).diff 1)).sub ((f.diff 2).diff 2)

def Terms.correction (f : Terms T) (n m p q : R) :=
  extra (f.left n * f.right p) (f.left m * f.right q)

theorem Terms.cancel (f : Terms T) (n m p q : R) :
    T (n*p) * T (m*q) + f.correction n m p q =
      T (m*p) * T (n*q) + f.correction m n p q := by
  rw [f.expand,f.expand,f.expand,f.expand]
  exact exchange (f.left n) (f.left m) (f.right p) (f.right q)

/-- Explicit order-four expansion of (1-Δ)². -/
def jets : Terms (fun p => screen (screen p)) := base.step.step

theorem jets_cancel (n m p q : R) :
    screen (screen (n*p)) * screen (screen (m*q)) + jets.correction n m p q =
      screen (screen (m*p)) * screen (screen (n*q)) + jets.correction m n p q :=
  jets.cancel _ _ _ _

#print axioms difference_sum
#print axioms complete
#print axioms exchange
#print axioms base
#print axioms Terms.sub
#print axioms Terms.diff
#print axioms Terms.step
#print axioms Terms.cancel
#print axioms jets
#print axioms jets_cancel
end Example

end ADM.LapseShell.Dual.Split
