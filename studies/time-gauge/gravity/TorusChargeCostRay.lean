import TorusChargeCostLower

/-! # A quantitative massless stress estimate on individual rays -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Cost
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

open Charge
variable {α β : Labels} {ψ : ℝ → ↥neutral}


/-- The spatial block of the massless kinetic stress. We use Lean's 0/0 = 0. -/
def tensor (v : I → ℝ) (i j : I) := v i * v j / size v

/-- Linearization at a nonzero ray in direction -d, extended by zero when d = 0. -/
def linear (d v : I → ℝ) (i j : I) :=
  proj d v * d i * d j - d i * v j - d j * v i

theorem direction_mul (v : I → ℝ) (j : I) : direction v j * size v = v j := by
  by_cases hv : size v = 0
  · rw [size_eq_zero.mp hv]
    simp [size]
  exact div_mul_cancel₀ _ hv

theorem proj_neg (d v : I → ℝ) : proj d (-v) = -proj d v := by simp [proj]

theorem linear_at (v : I → ℝ) (i j : I) : linear (direction v) (-v) i j = tensor v i j := by
  rw [linear,proj_neg,direction_eq,Pi.neg_apply,Pi.neg_apply,neg_mul,
    mul_comm (size v),direction_mul]
  unfold direction tensor
  ring

theorem scalar_limit (d : I → ℝ) {γ : Type} {l : Filter γ} {x : γ → I → ℝ} {v : I → ℝ}
    (h : ∀ j, Tendsto (fun p => x p j) l (𝓝 (v j))) :
    Tendsto (fun p => proj d (x p)) l (𝓝 (proj d v)) :=
  tendsto_finset_sum _ (fun j _ => (h j).const_mul _)

theorem coord_sq (v : I → ℝ) (j : I) : v j ^ 2 ≤ size v ^ 2 := by
  rw [size_sq]
  exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem pair_sq (v : I → ℝ) (i j : I) (h : i ≠ j) : v i ^ 2 + v j ^ 2 ≤ size v ^ 2 := by
  rw [size_sq]
  simpa [h] using Finset.sum_le_sum_of_subset_of_nonneg (f:=fun j => v j^2)
    (Finset.subset_univ ({i,j}:Finset I)) (fun _ _ _ => sq_nonneg _)

theorem size_add (u d : I → ℝ) : size (u + d)^2 = size u^2 + size d^2 + 2 * proj d u := by
  simp only [size_sq,proj,Pi.add_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The tangential linearization has a remainder bounded by twice the
gap in the supporting-plane inequality for Euclidean length. -/
theorem unit_bound {d u : I → ℝ} (hd : size d ≤ 1) (hu : size u ≤ 1) (i j : I) :
    |u i * u j - linear d u i j| ≤ 2 * (1 + proj d u) := by
  let e := 1 + proj d u
  let v := u + d
  have hds : size d ^ 2 ≤ 1 := pow_le_one₀ (size_nonneg _) hd
  have hus : size u ^ 2 ≤ 1 := pow_le_one₀ (size_nonneg _) hu
  have hv : size v ^ 2 ≤ 2 * e := by
    rw [show v = u + d from rfl,size_add]
    unfold e
    linarith
  have he : 0 ≤ e := by linarith [sq_nonneg (size v)]
  have hi : d i^2 ≤ 1 := (coord_sq _ _).trans hds
  have hj : d j^2 ≤ 1 := (coord_sq _ _).trans hds
  have ha : u i * u j - linear d u i j = v i * v j - e * (d i * d j) := by
    simp only [v,e,linear,Pi.add_apply]
    ring
  rw [ha]
  change |v i * v j - e * (d i * d j)| ≤ 2 * e
  apply abs_le.mpr
  by_cases hij : i = j
  · subst j
    rw [← sq,← sq]
    constructor <;> linarith [sq_nonneg (v i),(coord_sq v i).trans hv,
      mul_nonneg he (sq_nonneg (d i)),mul_le_of_le_one_right he hi]
  have hv' := (pair_sq v i j hij).trans hv
  have hd' : |d i * d j| ≤ 1 := abs_le.mpr (by
    constructor <;> nlinarith [sq_nonneg (d i + d j),sq_nonneg (d i - d j)])
  have hs : |e * (d i * d j)| ≤ e := by
    rw [abs_mul,abs_of_nonneg he]
    exact mul_le_of_le_one_right he hd'
  constructor <;> nlinarith [(abs_le.mp hs).1,(abs_le.mp hs).2,
    sq_nonneg (v i - v j),sq_nonneg (v i + v j)]

theorem proj_direction (d v : I → ℝ) : proj d (direction v) * size v = proj d v := by
  simp only [proj,Finset.sum_mul,mul_assoc,direction_mul]

theorem linear_direction (d v : I → ℝ) (i j : I) :
    linear d (direction v) i j * size v = linear d v i j := by
  rw [linear,sub_mul,sub_mul,mul_assoc _ (direction v i),
    mul_assoc _ (direction v j),direction_mul,direction_mul]
  rw [show proj d (direction v) * d i * d j * size v =
      proj d (direction v) * size v * d i * d j by ring, proj_direction]
  rfl

theorem tensor_bound {d : I → ℝ} (hd : size d ≤ 1) (v : I → ℝ) (i j : I) :
    |tensor v i j - linear d v i j| ≤ 2 * (size v + proj d v) := by
  have h := mul_le_mul_of_nonneg_right (unit_bound hd (direction_le v) i j) (size_nonneg v)
  have ht : direction v i * direction v j * size v = tensor v i j := by
    rw [mul_assoc,direction_mul]
    exact div_mul_eq_mul_div _ _ _
  rw [show |direction v i * direction v j - linear d (direction v) i j| * size v =
      |(direction v i * direction v j - linear d (direction v) i j) * size v| by
      rw [abs_mul,abs_of_nonneg (size_nonneg v)],
    sub_mul,ht,linear_direction,mul_assoc,add_mul,one_mul,proj_direction] at h
  exact h

#print axioms linear_at
#print axioms tensor_bound

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
