import ClockFlow.MeterModes

/-! Input and output apparatus eigenbases may differ. The input
weights are diagonal in the first basis, and the readout is a
function of output labels in the second. -/
noncomputable section
namespace ClockFlow.Meter
open Matrix Finset Flux
open scoped ComplexConjugate
variable {I L O : Type*}

def tap (q : L → ℝ) (U : Obs (L × I)) (l : L × L) : Obs I :=
  Matrix.of fun a b => Real.sqrt (q l.2) * U (l.1,a) (l.2,b)

theorem tap_simple {e : I → ℝ} {f : L → ℝ} {U : Obs (L × I)} (q : L → ℝ)
    (c : Across (total e f) (total e f) U) :
    Simple e (fun l : L × L => f l.1 - f l.2) (tap q U) := by
  intro l a b z
  have n : U (l.1,a) (l.2,b) ≠ 0 := by
    intro t
    simp [tap,t] at z
  have t : f l.1+e a=f l.2+e b := c _ _ n
  linarith

variable [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq L]
    {q : L → ℝ} {U : Obs (L × I)}

theorem column (h : Reversible U) (l : L) (i j : I) :
    ∑ m, ∑ a, conj (U (m,a) (l,i)) * U (m,a) (l,j) = (1 : Obs I) i j := by
  have z := congrArg (fun M : Obs (L × I) => M (l,i) (l,j)) h.1
  simpa [Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type,one_apply] using z

theorem tap_complete (h : Reversible U) (pos : ∀ l, 0 ≤ q l) (u : ∑ l, q l = 1) :
    Complete (tap q U) := by
  ext i j : 1
  rw [Matrix.sum_apply,Fintype.sum_prod_type,sum_comm]
  calc
    _ = ∑ l, (q l : ℂ) * (1 : Obs I) i j := by
      apply sum_congr rfl
      intro l _
      rw [← column h l,mul_sum]
      apply sum_congr rfl
      intro m _
      rw [Matrix.mul_apply,mul_sum]
      apply sum_congr rfl
      intro a _
      rw [conjTranspose_apply,tap,of_apply,of_apply,← starRingEnd_apply,map_mul,
        Complex.conj_ofReal]
      have g : ((Real.sqrt (q l)) : ℂ)^2 = q l := by
        exact_mod_cast Real.sq_sqrt (pos l)
      linear_combination conj (U (m,a) (l,i)) * U (m,a) (l,j) * g
    _ = (1 : Obs I) i j := by rw [← sum_mul,← Complex.ofReal_sum,u,Complex.ofReal_one,one_mul]

variable [Fintype O] [DecidableEq O]

structure Ready (e : I → ℝ) (f q : L → ℝ) (U : Obs (L × I)) : Prop where
  pos : ∀ l, 0 ≤ q l
  unit : ∑ l, q l = 1
  full : Reversible U
  fixed : Across (total e f) (total e f) U

def reported (q : L → ℝ) (U : Obs (L × I)) (tag : L → O) :=
  table (tap q U) (tag ∘ Prod.fst)

theorem Ready.instrument {e : I → ℝ} {f : L → ℝ} (h : Ready e f q U) (tag : L → O) :
    Instrument e (reported q U tag) :=
  instrument_of_columns _ (tap_simple _ h.fixed) (tap_complete h.full h.pos h.unit)

end ClockFlow.Meter
