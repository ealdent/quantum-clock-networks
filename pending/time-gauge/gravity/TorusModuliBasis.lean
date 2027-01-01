import LatticeShearProbe

/-! # The five homogeneous transverse trace-free directions on the flat torus -/
noncomputable section
namespace ADM.Quantum.TorusModuli
open TorusSpace Wheeler Filter LatticeLift
open LatticeCharge (Site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeShear (Probe)

abbrev Hom := Fin 5 → ℝ

/-- The first two coordinates multiply the normalized diagonal tensors
(1,-1,0) and (1,1,-2). The last three are the symmetric 01, 02, 12 pairs. -/
def matrix (x : Hom) : Tensor ℝ :=
  let a := Real.sqrt 2 / 2
  let b := Real.sqrt 6 / 6
  ![![a*x 0 + b*x 1, a*x 2, a*x 3],
    ![a*x 2, -a*x 0 + b*x 1, a*x 4],
    ![a*x 3, a*x 4, -2*b*x 1]]

def uniform (x : Hom) : Tensor R := fun i j => matrix x i j • (1:R)

def basis (i : Fin 5) : Tensor R := uniform (Pi.single i 1)

def project (θ : Tensor R) : Hom := fun i => avg (pair (basis i) θ)

theorem matrix_sym (x : Hom) : Sym (matrix x) := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem matrix_trace (x : Hom) : diag (matrix x) = 0 := by
  simp [diag,Fin.sum_univ_three,matrix]
  ring

theorem uniform_probe (x : Hom) : Probe (uniform x) := by
  constructor
  · intro i j
    rw [uniform,uniform,matrix_sym x i j]
  · rw [pair_delta,diag]
    simp only [uniform,← Finset.sum_smul]
    change diag (matrix x) • (1:R) = 0
    rw [matrix_trace,zero_smul]
  · intro i j
    rw [uniform,map_smul,map_one,smul_eq_mul,mul_one]

theorem uniform_add (x y : Hom) : uniform (x + y) = uniform x + uniform y := by
  funext i j
  simp only [uniform,Pi.add_apply,← add_smul]
  congr 1
  fin_cases i <;> fin_cases j <;> simp [matrix] <;> ring

theorem uniform_scale (x : Hom) (r : ℝ) : uniform (r • x) = r • uniform x := by
  funext i j
  simp only [uniform,Pi.smul_apply,smul_smul]
  congr 1
  fin_cases i <;> fin_cases j <;> simp [matrix,smul_eq_mul] <;> ring

@[simp] theorem uniform_zero : uniform 0 = 0 := by
  simpa only [zero_smul] using uniform_scale 0 0

theorem uniform_sum (x : Hom) : uniform x = ∑ i, x i • basis i := by
  let L : Hom →ₗ[ℝ] Tensor R :=
    ⟨⟨uniform,uniform_add⟩,fun r x => uniform_scale x r⟩
  have e : x = ∑ i, x i • (Pi.single i 1 : Hom) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  change L x = ∑ i, x i • L (Pi.single i 1)
  conv_lhs => rw [e,map_sum]
  simp only [map_smul]

private theorem half_square : (Real.sqrt 2 / 2)^2 = 1/2 := by
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

private theorem sixth_square : (Real.sqrt 6 / 6)^2 = 1/6 := by
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem matrix_pair (x y : Hom) : pair (matrix x) (matrix y) = ∑ i, x i * y i := by
  simp [pair,matrix,Fin.sum_univ_succ]
  linear_combination
    2 * (x 0*y 0 + x 2*y 2 + x 3*y 3 + x 4*y 4) * half_square +
    6 * (x 1*y 1) * sixth_square

theorem uniform_pair (x y : Hom) :
    avg (pair (uniform x) (uniform y)) = ∑ i, x i * y i := by
  rw [← matrix_pair]
  simp only [pair,uniform,smul_mul_assoc,one_mul,map_sum,map_smul,avg_one,
    smul_eq_mul,mul_one]

theorem basis_pair (i j : Fin 5) : avg (pair (basis i) (basis j)) = if i = j then 1 else 0 := by
  simp [basis,uniform_pair,Pi.single_apply,eq_comm]

@[simp] theorem project_uniform (x : Hom) : project (uniform x) = x := by
  funext i
  simp [project,basis,uniform_pair,Pi.single_apply]

/-- Every real symmetric trace-free matrix has unique coordinates. -/
theorem matrix_complete {A : Tensor ℝ} (hs : Sym A) (ht : diag A = 0) :
    ∃! x : Hom, matrix x = A := by
  rw [diag,Fin.sum_univ_three] at ht
  let x : Hom := ![Real.sqrt 2 / 2 * (A 0 0 - A 1 1),
    Real.sqrt 6 / 6 * (A 0 0 + A 1 1 - 2*A 2 2),
    2 * (Real.sqrt 2 / 2) * A 0 1, 2 * (Real.sqrt 2 / 2) * A 0 2,
    2 * (Real.sqrt 2 / 2) * A 1 2]
  have e : matrix x = A := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrix,x,hs 1 0,hs 2 0,hs 2 1] <;>
      ring_nf <;> simp only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)] <;> linarith only [ht]
  exact ⟨x,e,fun y hy => Function.LeftInverse.injective project_uniform
    (show uniform y = uniform x by funext i j; rw [uniform,uniform,e,hy])⟩

/-- Synthesis is onto all homogeneous symmetric trace-free tensors, including
the longitudinal tests in the shear obstruction. -/
theorem uniform_project {θ : Tensor R} (h : Probe θ) : uniform (project θ) = θ := by
  let A : Tensor ℝ := fun i j => eval 0 (θ i j)
  have hs : Sym A := fun i j => congrArg (eval 0) (h.sym i j)
  have ht : diag A = 0 := by
    simpa only [pair_delta,diag,map_sum] using congrArg (eval 0) h.trace
  obtain ⟨x,e,_⟩ := matrix_complete hs ht
  have hx : uniform x = θ := by
    funext i j
    rw [uniform,e]
    exact (h.fixed i j).symm
  rw [← hx,project_uniform]

#print axioms matrix_pair
#print axioms matrix_complete
#print axioms uniform_probe
#print axioms basis_pair
#print axioms uniform_project
end ADM.Quantum.TorusModuli
