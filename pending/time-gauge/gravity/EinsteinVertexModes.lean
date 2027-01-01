import EinsteinVertexBase

/-! A closed 3–4–5 family with three distinct frequencies.
The sign of each polarization is fixed explicitly. -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

open LatticeTT

def k₁ (n : ℕ) : Lattice := ![3*(n:ℤ),0,0]
def k₂ (n : ℕ) : Lattice := ![0,4*(n:ℤ),0]
def k₃ (n : ℕ) : Lattice := ![-3*(n:ℤ),-4*(n:ℤ),0]

def A₁ : Tensor ℝ := ![![0,0,0], ![0,1,0], ![0,0,-1]]
def A₂ : Tensor ℝ := ![![1,0,0], ![0,0,0], ![0,0,-1]]
def A₃ : Tensor ℝ := ![![16/25,-12/25,0], ![-12/25,9/25,0], ![0,0,-1]]

def wave₁ (n : ℕ) := tensor (k₁ n) A₁ (Real.pi/2)
def wave₂ (n : ℕ) := tensor (k₂ n) A₂ (Real.pi/2)
def wave₃ (n : ℕ) := tensor (k₃ n) A₃ (Real.pi/2)

@[local simp] private theorem entry_last {α : Type} (a : α) (b : Fin 2 → α) :
    Matrix.vecCons a b (2:I) = b 1 := rfl

theorem triangle (n : ℕ) : k₁ n + k₂ n + k₃ n = 0 := by
  funext i
  fin_cases i <;> simp [k₁,k₂,k₃]

theorem tt₁ (n : ℕ) : TT (k₁ n) A₁ := by
  refine ⟨?_,?_,?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · norm_num [diag, Fin.sum_univ_three, A₁]
  · intro j; fin_cases j <;> norm_num [Fin.sum_univ_three, k₁, A₁]

theorem tt₂ (n : ℕ) : TT (k₂ n) A₂ := by
  refine ⟨?_,?_,?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · norm_num [diag, Fin.sum_univ_three, A₂]
  · intro j; fin_cases j <;> norm_num [Fin.sum_univ_three, k₂, A₂]

theorem tt₃ (n : ℕ) : TT (k₃ n) A₃ := by
  refine ⟨?_,?_,?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · norm_num [diag, Fin.sum_univ_three, A₃]
  · intro j; fin_cases j <;> norm_num [Fin.sum_univ_three, k₃, A₃] <;> ring

theorem norm₁ : pair A₁ A₁ = 2 := by norm_num [pair, Fin.sum_univ_three,A₁]
theorem norm₂ : pair A₂ A₂ = 2 := by norm_num [pair, Fin.sum_univ_three,A₂]
theorem norm₃ : pair A₃ A₃ = 2 := by norm_num [pair, Fin.sum_univ_three,A₃]

theorem freq₁ (n : ℕ) : freq (k₁ n) = 3 * (n:ℝ) := by
  have e : freqSq (k₁ n) = (3*(n:ℝ))^2 := by norm_num [freqSq,Fin.sum_univ_three,k₁]
  rw [freq, e, Real.sqrt_sq (by positivity)]

theorem freq₂ (n : ℕ) : freq (k₂ n) = 4 * (n:ℝ) := by
  have e : freqSq (k₂ n) = (4*(n:ℝ))^2 := by norm_num [freqSq,Fin.sum_univ_three,k₂]
  rw [freq, e, Real.sqrt_sq (by positivity)]

theorem freq₃ (n : ℕ) : freq (k₃ n) = 5 * (n:ℝ) := by
  have e : freqSq (k₃ n) = (5*(n:ℝ))^2 := by norm_num [freqSq,Fin.sum_univ_three,k₃]; ring
  rw [freq, e, Real.sqrt_sq (by positivity)]

theorem ne₁ {n : ℕ} (hn : 0 < n) : k₁ n ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [k₁,hn.ne'] at this

theorem ne₂ {n : ℕ} (hn : 0 < n) : k₂ n ≠ 0 := by
  intro h
  have := congrFun h 1
  simp [k₂,hn.ne'] at this

theorem ne₃ {n : ℕ} (hn : 0 < n) : k₃ n ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [k₃,hn.ne'] at this

#print axioms triangle
#print axioms tt₃
#print axioms norm₃
#print axioms freq₃
end ADM.Quantum.EinsteinVertex
