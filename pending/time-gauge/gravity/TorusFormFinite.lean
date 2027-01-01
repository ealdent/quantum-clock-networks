import TorusQuantumModel

/-! # A supported unit vector for the weighted vacuum column of a finite block -/
noncomputable section
namespace ADM.Quantum.TorusForm
open Filter Set
open LatticeCharge (Site)
open TorusQuantum
open ScaleTT (waveSites waveSites_freq waveSites_disjoint widthConstant widthConstant_pos)
open scoped Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 990000

variable {α : Type} [Fintype α]

/-- Squared norm with a diagonal positive weight in the occupation basis. -/
def sq (W : α → ℝ) (x : α → ℂ) : ℝ := ∑ i, W i * ‖x i‖^2

/-- Vacuum-to-vector amplitude, with column V and complex-conjugate test vector. -/
def read (V x : α → ℂ) : ℂ := ∑ i, conj (x i) * V i

/-- The dual weighted norm squared, using just the selected output occupations. -/
def mass (W : α → ℝ) (V : α → ℂ) (A : Finset α) : ℝ := ∑ i ∈ A, ‖V i‖^2 / W i

variable (W : α → ℝ) (V : α → ℂ)

theorem sq_scale (x : α → ℂ) (a : ℝ) :
    sq W (fun i => (a:ℂ) * x i) = a^2 * sq W x := by
  rw [sq,sq,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]; ring

theorem read_scale (x : α → ℂ) (a : ℝ) :
    read V (fun i => (a:ℂ) * x i) = a * read V x := by
  simp only [read,map_mul,Complex.conj_ofReal,Finset.mul_sum,mul_assoc]

variable (A : Finset α) [DecidableEq α]

def dualTest (i : α) : ℂ := if i ∈ A then V i / W i else 0

theorem sq_dualTest (hw : ∀ i, 0 < W i) : sq W (dualTest W V A) = mass W V A := by
  have h (i : α) : W i * ‖dualTest W V A i‖^2 =
      if i ∈ A then ‖V i‖^2 / W i else 0 := by
    have hi := hw i
    by_cases he : i ∈ A
    · rw [if_pos he,dualTest,if_pos he,norm_div,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hi,div_pow]
      field_simp
    · simp [dualTest,he]
  simp only [sq,h,Finset.sum_ite_mem,Finset.univ_inter,mass]

theorem read_dualTest : read V (dualTest W V A) = ↑(mass W V A) := by
  have h (i : α) : conj (dualTest W V A i) * V i =
      if i ∈ A then Complex.ofReal (‖V i‖^2 / W i) else 0 := by
    by_cases he : i ∈ A
    · rw [if_pos he,dualTest,if_pos he,map_div₀,Complex.conj_ofReal,mul_comm,
        ← mul_div_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_div]
    · simp [dualTest,he]
  simp only [read,h,Finset.sum_ite_mem,Finset.univ_inter,mass,Complex.ofReal_sum]

/-- The chosen vector has no support beyond A and is phase-aligned with the column.
In particular there is no cancellation among the selected amplitudes. -/
theorem aligned_unit (hw : ∀ i, 0 < W i) (h : 0 < mass W V A) :
    ∃ x : α → ℂ, (∀ i, i ∉ A → x i = 0) ∧ sq W x = 1 ∧
      read V x = ↑(Real.sqrt (mass W V A)) := by
  let d := Real.sqrt (mass W V A)
  have hd : 0 < d := Real.sqrt_pos.mpr h
  have hs : d^2 = mass W V A := Real.sq_sqrt h.le
  refine ⟨fun i => ((d⁻¹:ℝ):ℂ) * dualTest W V A i,
    fun i hi => by simp [dualTest,hi],?_,?_⟩
  · rw [sq_scale,sq_dualTest W V A hw,← hs]
    field_simp
  · rw [read_scale,read_dualTest,← Complex.ofReal_mul]
    change Complex.ofReal _ = Complex.ofReal d
    rw [← hs]
    field_simp

#print axioms sq_dualTest
#print axioms read_dualTest
#print axioms aligned_unit

end ADM.Quantum.TorusForm
