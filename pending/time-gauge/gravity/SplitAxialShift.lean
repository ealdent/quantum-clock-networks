import SplitAxialShiftFlat

/-! # Exact vanishing of every nodal spatial constraint for axial momenta -/
noncomputable section
namespace ADM.Split.AxialData
open SplitLimit TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ}

open Dispersion (Axial)

theorem axial_transverse (p : ℝ) {a b : Cell n → ℝ} (ha : Axial a) (hb : Axial b) :
    Axial (transverse p a b) := by
  intro x y h
  rw [transverse, transverse, ha x y h, hb x y h]

theorem divergence_general (p : ℝ) {v a b : Cell n → ℝ}
    (hv : Axial v) (ha : Axial a) (hb : Axial b) (t : ℝ) (k : I) :
    divergence (general p v a b t) k = 0 := by
  apply sum_eq_zero
  intro i _
  let u : Cell n → ℝ := fun x => momentumAt (general p v a b t) x i k
  funext x
  change FlatPair.difference r1 i u x = 0
  by_cases hi : i = 0
  · subst i
    fin_cases k <;> simp [FlatPair.difference, u, momentumAt_general, tensor]
  have hu : Axial u := by
    intro y w h
    simp only [u, momentumAt_general, hv y w h, ha y w h, hb y w h]
  exact hu.off r1 hi x

theorem divergence_data (p : ℝ) {a b : Cell n → ℝ}
    (ha : Axial a) (hb : Axial b) (t : ℝ) (k : I) :
    divergence (data p a b t) k = 0 :=
  divergence_general p (axial_transverse p ha hb) ha hb t k

theorem spatial_general (p : ℝ) {v a b : Cell n → ℝ}
    (hv : Axial v) (ha : Axial a) (hb : Axial b) (t : ℝ) (X : Vec R) :
    (grid n (NodeShift.spatial X)).eval (general p v a b t) = 0 :=
  (flat_general p v a b t).spatial_zero (divergence_general p hv ha hb t) X

theorem spatial_data (p : ℝ) {a b : Cell n → ℝ} (ha : Axial a) (hb : Axial b)
    (t : ℝ) (X : Vec R) : (grid n (NodeShift.spatial X)).eval (data p a b t) = 0 :=
  spatial_general p (axial_transverse p ha hb) ha hb t X

#print axioms axial_transverse
#print axioms divergence_general
#print axioms divergence_data
#print axioms spatial_general
#print axioms spatial_data

end ADM.Split.AxialData
