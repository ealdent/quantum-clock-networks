import TorusOsgoodBands

/-! # Dimension-independent estimates on partial sums of levels -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 480000
variable {E : Type} [NormedAddCommGroup E]
  {h t δ ε : ℝ}

variable {ι : Type} {H : Type} [NormedAddCommGroup H]

variable {p : Bands ι} {u w : ι → E → H} {high : Bool} {b d g l : ℝ}

def Budget (p : Bands ι) (high : Bool) (h b : ℝ) (u : ι → E → H) : Prop :=
  ∀ (x : E) (S : Finset ι), ∑ i ∈ S, p.cost high i * ‖u i x‖^2 ≤ h*b^2*‖x‖^2

/-- g and l bound the high first-derivative and low second-derivative
sums of squares. When high = false we pay only for the low Hessian. -/
theorem budget_of_frames (hh : 0 ≤ h)
    (bh : high = true → ∀ (x : E) (S : Finset ι),
      ∑ i ∈ S, (p.high i:ℝ) * ‖u i x‖^2 ≤ h*g*‖x‖^2)
    (bl : ∀ (x : E) (S : Finset ι),
      ∑ i ∈ S, p.pairs i * ‖u i x‖^2 ≤ h^2*l*‖x‖^2)
    (hb : (if high then g else 0) + h/2*l ≤ b^2) : Budget p high h b u := by
  intro x S
  have hi : ∑ i ∈ S, (if high then (p.high i:ℝ) else 0) * ‖u i x‖^2 ≤
      h*(if high then g else 0)*‖x‖^2 := by
    cases high
    · simp
    · exact bh rfl x S
  simp only [Bands.cost,add_mul,Finset.sum_add_distrib,div_mul_eq_mul_div,← Finset.sum_div]
  refine (add_le_add hi (div_le_div_of_nonneg_right (bl x S) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb hh) (sq_nonneg ‖x‖))

variable [InnerProductSpace ℂ H]

def weighted (r : ι → ℝ) (u w : ι → E → H) (x y : E) (i : ι) : ℂ :=
  (r i:ℂ) * ⟪u i x,w i y⟫_ℂ

def counted (p : Bands ι) (i : ι) : ℝ := p.number i

theorem partial_error (hh : 0 ≤ h) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hu : Budget p high h b u) (hw : Budget p high h d w)
    (hc : Cancel p high u w) (x y : E) (S : Finset ι) :
    ‖∑ i ∈ S, (weighted (counted p) u w x y i - weighted p.outside u w x y i)‖ ≤
      ‖x‖ * (h*b*d*‖y‖) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g:=fun i => p.cost high i * (‖u i x‖ * ‖w i y‖)) (fun i _ => ?_)).trans ?_)
  · simpa only [weighted,counted,Complex.ofReal_natCast] using hc.majorant i x y
  apply le_of_sq_le_sq _ (by positivity)
  have hcauchy := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul S
    (f:=fun i => p.cost high i * ‖u i x‖^2) (g:=fun i => p.cost high i * ‖w i y‖^2)
    (r:=fun i => p.cost high i * (‖u i x‖ * ‖w i y‖))
    (fun i _ => mul_nonneg (p.cost_nonneg _ i) (sq_nonneg _))
    (fun i _ => mul_nonneg (p.cost_nonneg _ i) (sq_nonneg _))
    (fun _ _ => by ring)
  refine hcauchy.trans ((mul_le_mul (hu x S) (hw y S) ?_ (by positivity)).trans (le_of_eq (by ring)))
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (p.cost_nonneg _ i) (sq_nonneg _))

#print axioms budget_of_frames
#print axioms partial_error
end ADM.Quantum.Osgood
