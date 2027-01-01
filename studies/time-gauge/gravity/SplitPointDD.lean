import SplitPointDDParts

/-! The unshifted spatial bracket vanishes for arbitrary shifts on the axial family. -/
noncomputable section
namespace ADM.Split.PointDD
open SplitLimit TorusSpace Finset SplitADM Repeat EvenNode ShiftFlow
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ} {z : Raw n}

/-- The two second-derivative terms cancel against their corresponding first
derivative products. The remaining two products are symmetric in the shifts. -/
theorem response_mean (hp : RowInvariant z) (X Y : Vec R) (i j k : I) :
    mean n (response z X Y i j k) =
      mean n ((fun x => momentumAt z x i j) *
        (gridDiff n i r1 (sample n (X k)) * gridDiff n j r1 (sample n (Y k)) +
          gridDiff n j r1 (sample n (X k)) * gridDiff n i r1 (sample n (Y k)))) := by
  let P := fun x => momentumAt z x i j
  let D := fun l => gridDiff n l r1
  let u := sample n (X k)
  let v := fun l => sample n (Y l)
  have he : response z X Y i j k =
      P * (u * D k (D i (v j)) + D i u * D k (v j)) +
      P * (u * D k (D j (v i)) + D j u * D k (v i)) +
      P * (D i u * D j (v k) + D j u * D i (v k)) := by
    simp only [P, u, v, D, response, strain, map_add]
    ring
  have hi : ConstantAlong i P := hp i j
  have hj : ConstantAlong j P := hp.column i j
  rw [he, map_add, map_add, hi.parts k u (v j), hj.parts k u (v i), zero_add, zero_add]

theorem response_symm (hp : RowInvariant z) (X Y : Vec R) (i j k : I) :
    mean n (response z X Y i j k) = mean n (response z Y X i j k) := by
  rw [response_mean hp, response_mean hp]
  apply congrArg (mean n)
  ring

theorem vary_symm (hp : RowInvariant z) (X Y : Vec R) :
    (localShift X).grid n (vary z Y) = (localShift Y).grid n (vary z X) := by
  rw [vary_grid, vary_grid]
  simp only [response_symm hp X Y]

theorem dd_invariant (hz : AxialData.Flat z) (hp : RowInvariant z) (X Y : Vec R) :
    poisson ((localShift X).grid n) ((localShift Y).grid n) z = 0 := by
  rw [bracket hz, vary_symm hp X Y, sub_self]

theorem dd_general (p : ℝ) {v a b : Cell n → ℝ}
    (hv : Dispersion.Axial v) (ha : Dispersion.Axial a) (hb : Dispersion.Axial b)
    (t : ℝ) (X Y : Vec R) :
    poisson ((localShift X).grid n) ((localShift Y).grid n)
      (AxialData.general p v a b t) = 0 :=
  dd_invariant (AxialData.flat_general p v a b t) (invariant_general p hv ha hb t) X Y

theorem dd (p : ℝ) {a b : Cell n → ℝ}
    (ha : Dispersion.Axial a) (hb : Dispersion.Axial b) (t : ℝ) (X Y : Vec R) :
    poisson ((localShift X).grid n) ((localShift Y).grid n) (AxialData.data p a b t) = 0 :=
  dd_invariant (AxialData.flat_data p a b t) (invariant_data p ha hb t) X Y

#print axioms response_mean
#print axioms response_symm
#print axioms vary_symm
#print axioms dd_invariant
#print axioms dd_general
#print axioms dd

end ADM.Split.PointDD
