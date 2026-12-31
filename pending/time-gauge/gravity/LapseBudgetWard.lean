import LapseBudgetObstruction

/-! # Testing the spatial response in the Hilbert norm -/
noncomputable section
namespace ADM.LapseShell.Budget
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {k : Mode} {i : Axis} {r u v p q x y A C b : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {s : Array 3 E} {f : Mode → ℝ}
variable {S : Type} [CommRing S] {w : Waves 3 S} {t : Study S E}

def charge (k : Mode) := weight (height k) * height k

theorem charge_pos (k : Mode) : 0 < charge k :=
  mul_pos (weight_pos (height_pos k)) (height_pos k)

theorem charge_cost (k : Mode) :
    charge k * height k ^ 2 = cost (height k) := by
  have hp := height_pos k
  unfold charge cost weight
  field_simp

theorem charge_seven (k : Mode) :
    charge k ^ 2 * height k ^ 7 = cost (height k) := by
  have hp := height_pos k
  unfold charge cost weight
  field_simp

theorem charge_ten (k : Mode) : charge k ^ 2 = 1 / height k ^ 10 := by
  have hp := height_pos k
  unfold charge weight
  field_simp

/-- Uniform on the four quadratures of every outgoing edge.
    A nonnegative summable remainder can equally cover long spikes. -/
def VectorGrowth (w : Waves 3 S) (out : S → S → E) (A : ℝ) (f : Mode → ℝ) :=
  ∀ (k : Mode) (i : Axis) (N : S), N = w.C i ∨ N = w.S₁ i → ∀ q, Study.Mode w k q →
    charge k ^ 2 * ‖out N q‖^2 ≤ A*cost (height k)+f k

def Discrepancy (t : Study S E) (w : Waves 3 S) (out : S → S → E) (A : ℝ)
    (f : Mode → ℝ) :=
  ∀ (k : Mode) (i : Axis) (N : S), N = w.C i ∨ N = w.S₁ i →
    ∀ p q, Study.Mode w (next k i) p → Study.Mode w k q →
    charge k * |t.form N p q - realPair (t.F p t.ψ.val) (out N q)| ≤ A*cost (height k)+f k

theorem weighted_inner (z y : E) (k : Mode) :
    charge k * |realPair z y| ≤ ‖z‖^2 + charge k^2 * ‖y‖^2 := by
  have h := mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm ⟪z,y⟫_ℂ).trans (norm_inner_le_norm z y)) (charge_pos k).le
  unfold realPair
  nlinarith only [h,sq_nonneg (‖z‖-charge k*‖y‖),sq_nonneg ‖z‖,sq_nonneg (charge k*‖y‖)]

theorem marked {p : S} (h : Study.Mode w k p) :
    ‖t.F p t.ψ.val‖^2 ≤ power ((t.table w).mark k) := by
  rcases h with rfl|rfl
  · exact le_add_of_nonneg_right (sq_nonneg _)
  exact le_add_of_nonneg_left (sq_nonneg _)
#print axioms charge_pos
#print axioms charge_cost
#print axioms charge_seven
#print axioms charge_ten
#print axioms weighted_inner
#print axioms marked

end ADM.LapseShell.Budget
