import TorusOsgoodHeisenberg

/-! # Low and high antiholomorphic occupation weights -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 480000
variable {E : Type}
  {h t δ ε : ℝ}

variable {ι : Type} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The index labels the orthogonal antiholomorphic levels of the ambient
Gaussian space. Only the two total occupation numbers enter the bound. -/
structure Bands (ι : Type) where
  low : ι → ℕ
  high : ι → ℕ

def Bands.number (p : Bands ι) (i : ι) := p.low i + p.high i

def Bands.outside (p : Bands ι) (i : ι) : ℝ := if p.number i = 0 then 0 else 1

def Bands.excess (p : Bands ι) (i : ι) : ℝ := (p.number i : ℝ) - p.outside i

def Bands.pairs (p : Bands ι) (i : ι) : ℝ := (p.low i : ℝ) * ((p.low i:ℝ)-1)

def Bands.cost (p : Bands ι) (high : Bool) (i : ι) : ℝ :=
  (if high then (p.high i:ℝ) else 0) + p.pairs i / 2

theorem Bands.excess_nonneg (p : Bands ι) (i : ι) : 0 ≤ p.excess i := by
  unfold excess outside
  split
  · simp_all
  · have h : 1 ≤ p.number i := by omega
    exact sub_nonneg.mpr (by exact_mod_cast h)

theorem Bands.pairs_nonneg (p : Bands ι) (i : ι) : 0 ≤ p.pairs i := by
  by_cases h : p.low i = 0
  · simp [pairs,h]
  have h1 : (1:ℝ) ≤ p.low i := by exact_mod_cast (show 1 ≤ p.low i by omega)
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h1)

theorem Bands.cost_nonneg (p : Bands ι) (high : Bool) (i : ι) : 0 ≤ p.cost high i := by
  have hw := p.pairs_nonneg i
  unfold cost
  split <;> positivity

theorem Bands.excess_le (p : Bands ι) (i : ι) : p.excess i ≤ p.cost true i := by
  by_cases h : p.number i = 0
  · have he : p.excess i = 0 := by simp [excess,outside,h]
    rw [he]
    exact p.cost_nonneg _ _
  rw [excess,outside,if_neg h]
  simp only [number,Nat.cast_add,cost,if_true,pairs]
  by_cases h1 : p.low i ≤ 1
  · have hr : (p.low i:ℝ) ≤ 1 := by exact_mod_cast h1
    have hp := p.pairs_nonneg i
    unfold pairs at hp
    linarith
  have hr : (2:ℝ) ≤ p.low i := by exact_mod_cast (show 2 ≤ p.low i by omega)
  nlinarith [mul_nonneg (show 0 ≤ (p.low i:ℝ)-1 by linarith) (sub_nonneg.mpr hr)]

variable {p : Bands ι} {u w : ι → E → H} {high : Bool}

/-- When the high cost is omitted the paired coefficients vanish on
any excited high level. One low-only symbol is sufficient. -/
def Cancel (p : Bands ι) (high : Bool) (u w : ι → E → H) : Prop :=
  ∀ i, high = false → p.high i ≠ 0 → ∀ x y, ⟪u i x,w i y⟫_ℂ = 0

theorem Cancel.symm (h : Cancel p high u w) : Cancel p high w u := by
  intro i hi he x y
  rw [← inner_conj_symm,h i hi he y x,map_zero]

theorem cancel_all (p : Bands ι) (u w : ι → E → H) : Cancel p true u w := by
  intro _ h
  contradiction

theorem cancel_low (p : Bands ι) {w : ι → E → H} (u : ι → E → H)
    (h : ∀ i, p.high i ≠ 0 → ∀ y, w i y = 0) : Cancel p false u w := by
  intro i _ he x y
  rw [h i he y,inner_zero_right]

theorem Cancel.majorant (hc : Cancel p high u w) (i : ι) (x y : E) :
    ‖(p.number i:ℂ)*⟪u i x,w i y⟫_ℂ - (p.outside i:ℂ)*⟪u i x,w i y⟫_ℂ‖ ≤
      p.cost high i * (‖u i x‖ * ‖w i y‖) := by
  by_cases he : ⟪u i x,w i y⟫_ℂ = 0
  · rw [he,mul_zero,mul_zero,sub_zero,norm_zero]
    exact mul_nonneg (p.cost_nonneg _ _) (by positivity)
  have hc' : p.excess i ≤ p.cost high i := by
    cases high
    · have hh : p.high i = 0 := Classical.byContradiction fun hn => he (hc i rfl hn x y)
      simpa [Bands.cost,hh] using p.excess_le i
    · exact p.excess_le i
  have hcast : (p.number i:ℂ) - (p.outside i:ℂ) = (p.excess i:ℂ) := by
    simp [Bands.excess]
  rw [← sub_mul,hcast,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p.excess_nonneg i)]
  exact mul_le_mul hc' (norm_inner_le_norm _ _) (norm_nonneg _) (p.cost_nonneg _ _)

#print axioms Bands.excess_le
#print axioms Cancel.majorant
end ADM.Quantum.Osgood
