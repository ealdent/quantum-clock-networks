import SplitAxialDataRead

/-! Exact vanishing and the condition on the transverse trace for both lattice normals. -/
noncomputable section
namespace ADM.Split.AxialData
open SplitLimit TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ}

theorem kinetic_value (p : ℝ) (v a b : Cell n → ℝ) (t : ℝ) (x : Cell n) :
    read (general p v a b t) x kinetic =
      t ^ 2 * (p ^ 2 / 2 - p * v x + 2 * ((a x) ^ 2 + (b x) ^ 2)) := by
  rw [(flat_general p v a b t).read_kinetic, momentumAt_general, tensor_kinetic,
    show half ℝ = 1 / 2 from rfl]
  ring

theorem normal_value (p : ℝ) (v a b : Cell n → ℝ) (t : ℝ) (f : R) (x : Cell n) :
    read (general p v a b t) x (normal f) =
      eval (node n x) f * (t ^ 2 * (p ^ 2 / 2 - p * v x + 2 * ((a x) ^ 2 + (b x) ^ 2))) := by
  rw [normal, read_mul, read_coeff, read_add, (flat_general p v a b t).read_potential,
    add_zero, kinetic_value]

theorem normalEdge_value (p : ℝ) (v a b : Cell n → ℝ) (t : ℝ) (f : R) (x : Cell n) :
    read (general p v a b t) x (Laplace.normalEdge f) =
      eval (node n x) f * (t ^ 2 * (p ^ 2 / 2 - p * v x + 2 * ((a x) ^ 2 + (b x) ^ 2))) := by
  rw [Laplace.normalEdge, read_mul, read_coeff, read_add,
    (flat_general p v a b t).read_potentialEdge, add_zero, kinetic_value]

theorem kinetic_iff {p : ℝ} (hp : p ≠ 0) (v a b : Cell n → ℝ) (t : ℝ) (x : Cell n) :
    read (general p v a b t) x kinetic = 0 ↔ t = 0 ∨ v x = transverse p a b x := by
  rw [kinetic_value, scaled_iff hp, transverse]

theorem normal_iff {p : ℝ} (hp : p ≠ 0) (v a b : Cell n → ℝ) (t : ℝ) (x : Cell n) :
    (∀ f : R, read (general p v a b t) x (normal f) = 0) ↔
      t = 0 ∨ v x = transverse p a b x := by
  rw [← kinetic_iff hp v a b t x]
  simp only [normal, read_mul, read_add, read_coeff, (flat_general p v a b t).read_potential,
    add_zero]
  exact ⟨fun h => by simpa using h 1, fun h f => by rw [h, mul_zero]⟩

theorem normalEdge_iff {p : ℝ} (hp : p ≠ 0) (v a b : Cell n → ℝ) (t : ℝ) (x : Cell n) :
    (∀ f : R, read (general p v a b t) x (Laplace.normalEdge f) = 0) ↔
      t = 0 ∨ v x = transverse p a b x := by
  rw [← normal_iff hp v a b t x]
  simp only [normalEdge_value, normal_value]

theorem read_kinetic {p : ℝ} (hp : p ≠ 0) (a b : Cell n → ℝ) (t : ℝ) (x : Cell n) :
    read (data p a b t) x kinetic = 0 :=
  (kinetic_iff hp _ a b t x).mpr (Or.inr rfl)

theorem read_normal {p : ℝ} (hp : p ≠ 0) (a b : Cell n → ℝ) (t : ℝ) (f : R) (x : Cell n) :
    read (data p a b t) x (normal f) = 0 :=
  (normal_iff hp (transverse p a b) a b t x).mpr (Or.inr rfl) f

theorem read_normalEdge {p : ℝ} (hp : p ≠ 0) (a b : Cell n → ℝ) (t : ℝ) (f : R) (x : Cell n) :
    read (data p a b t) x (Laplace.normalEdge f) = 0 :=
  (normalEdge_iff hp (transverse p a b) a b t x).mpr (Or.inr rfl) f

theorem grid_zero_of_read {z : Raw n} {e : E} (h : ∀ x, read z x e = 0) :
    (grid n e).eval z = 0 := by
  rw [eval_grid]
  change (count n)⁻¹ * (∑ x, read z x e) = 0
  simp only [h, sum_const_zero, mul_zero]

theorem grid_normal {p : ℝ} (hp : p ≠ 0) (a b : Cell n → ℝ) (t : ℝ) (f : R) :
    (grid n (normal f)).eval (data p a b t) = 0 :=
  grid_zero_of_read (read_normal hp a b t f)

theorem grid_normalEdge {p : ℝ} (hp : p ≠ 0) (a b : Cell n → ℝ) (t : ℝ) (f : R) :
    (grid n (Laplace.normalEdge f)).eval (data p a b t) = 0 :=
  grid_zero_of_read (read_normalEdge hp a b t f)

#print axioms kinetic_value
#print axioms normal_value
#print axioms normalEdge_value
#print axioms kinetic_iff
#print axioms normal_iff
#print axioms normalEdge_iff
#print axioms read_kinetic
#print axioms read_normal
#print axioms read_normalEdge
#print axioms grid_zero_of_read
#print axioms grid_normal
#print axioms grid_normalEdge

end ADM.Split.AxialData
