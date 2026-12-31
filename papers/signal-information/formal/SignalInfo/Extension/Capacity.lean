import SignalInfo.Extension.Examples

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

/-- Transfer for every prior, including the boundary of the probability simplex. -/
theorem entropyFromGram (hp : ∀ i, 0 ≤ p i) (x : Vectors n d) :
    vNEntropy (avgState_posSemidef hp x).isHermitian = vNEntropy (gram_pos p x).isHermitian := by
  suffices avgState p x = weighted p x * (weighted p x)ᴴ from
    (congr_entropy this _ _).trans (vNEntropy_mul_conjTranspose_eq (weighted p x))
  ext a b
  simp only [weighted,avgState,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_apply,conjTranspose_apply,of_apply,star_mul',Complex.star_def,Complex.conj_ofReal]
  apply sum_congr rfl
  intro i _
  have e : (Real.sqrt (p i):ℂ)^2 = p i := by exact_mod_cast Real.sq_sqrt (hp i)
  linear_combination -x i a * (starRingEnd ℂ) (x i b) * e

theorem sameCapacityData {m : ℕ} {x : Vectors n d} {y : Vectors n m}
    (u : SignalLab.Units x) (v : SignalLab.Units y)
    (h : ∀ i j, i ≠ j → overlap x i j = overlap y i j) (hp : ∀ i, 0 ≤ p i) :
    vNEntropy (avgState_posSemidef hp x).isHermitian =
    vNEntropy (avgState_posSemidef hp y).isHermitian := by
  rw [entropyFromGram hp,entropyFromGram hp]
  apply congr_entropy
  have a (i j) : overlap x i j = overlap y i j := by
    by_cases b : i = j
    · subst j; rw [overlap_self,overlap_self,u,v]
    exact h i j b
  have k {d : ℕ} (z : Vectors n d) (i j) : gram p z i j =
      (Real.sqrt (p i):ℂ) * ↑(Real.sqrt (p j)) * overlap z i j := by
    simp only [SignalLab.gram,weighted,overlap,Matrix.mul_apply,conjTranspose_apply,of_apply,star_mul',
      Complex.star_def,Complex.conj_ofReal,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  ext i j; rw [k,k,a]

def atThirds (x : Vectors 3 d) (C : ℝ) :=
  (∀ (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i), ∑ i, p i = 1 →
    vNEntropy (avgState_posSemidef hp x).isHermitian ≤ C) ∧ info thirds x = C

theorem capacities {m : ℕ} {x : Vectors 3 d} {y : Vectors 3 m}
    (u : SignalLab.Units x) (v : SignalLab.Units y)
    (h : ∀ i j, i ≠ j → overlap x i j = -(1/2:ℂ))
    (k : ∀ i j, i ≠ j → overlap y i j = (5/8:ℂ)) :
    (∀ i j, i ≠ j → closeness x i j < closeness y i j) ∧
    atThirds x (Real.log 2) ∧ atThirds y (Real.log 2+1/4*Real.log (32/27)) ∧
    0 < 1/4*Real.log (32/27) := by
  have t : ∀ i, 0 ≤ third i := fun i => (thirds i).le
  have r (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i) := sameCapacityData u mbStates_unit
    (fun i j b => (h i j b).trans (mbStates_overlap b).symm) hp
  have s (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i) := sameCapacityData v defStates_unit
    (fun i j b => (k i j b).trans (defStates_overlap b).symm) hp
  refine ⟨?_,⟨fun p hp l => (r p hp).trans_le (mbStates_capacity_le hp l),
    (r third t).trans mbStates_uniform_entropy⟩,⟨fun p hp l =>
    (s p hp).trans_le (defStates_capacity_exact.1 p hp l),
    (s third t).trans defStates_capacity_exact.2⟩,mul_pos (by norm_num) (Real.log_pos (by norm_num))⟩
  intro i j b
  rw [closeness,closeness,h i j b,k i j b]
  norm_num

end SignalRead.Extension
