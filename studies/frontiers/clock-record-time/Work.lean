import Frontiers.clock_record_time.extensions.Price

/-! A nonempty calibrated input, and stability of the premise under
additional work registers. -/
namespace BinaryRecord
open Matrix
open scoped InnerProductSpace
noncomputable section

def exampleSector := Submodule.span ℂ ({pack C} : Set (Space B))

theorem in_sector : pack C ∈ exampleSector := Submodule.subset_span (Set.mem_singleton _)

theorem example_unit : ‖pack C‖ = 1 := by
  simpa using encoding_unit (V := (1:Bit)) (by simp)

theorem example_valid : Calibrated exampleSector := by
  intro v mem unit
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp mem
  rw [norm_smul, example_unit, mul_one] at unit
  rw [show unpack (a • pack C) = a • C from rfl, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Complex.star_def, mul_comm _ a, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, unit]
  simp

theorem concrete :
    ∃ S T : Bit, Sᴴ*S+Tᴴ*T=1 ∧ error S T = 0 ∧
      1 - (acceptance exampleSector S + acceptance exampleSector T) = 7/16 := by
  obtain ⟨S,T,complete,h⟩ := sharp example_valid (show (0:ℝ) ∈ Set.Icc 0 1 by norm_num)
  have a := h ⟨pack C,in_sector⟩ example_unit
  have eq : columns exampleSector ⟨pack C,in_sector⟩ = 1 := right_inverse
  refine ⟨S,T,complete,?_⟩
  simpa [eq] using a

variable {M W : Type*} [Fintype M] [Fintype W] {P : Submodule ℂ (Space M)}

theorem homogeneous (hp : Calibrated P) (v : Space M) (hv : v ∈ P) :
    (unpack v)ᴴ * unpack v = ((‖v‖^2 : ℝ) : ℂ) • (Cᴴ*C) := by
  by_cases hz : v = 0
  · rw [hz, show unpack (0:Space M) = 0 from rfl]
    simp
  have pos := norm_pos_iff.mpr hz
  let a : ℂ := ‖v‖
  have nz : a ≠ 0 := by dsimp [a]; exact_mod_cast pos.ne'
  have unit : ‖a⁻¹ • v‖ = 1 := by
    rw [norm_smul]; simp [a, Complex.norm_real, pos.ne']
  have q := hp _ (P.smul_mem _ hv) unit
  have e : unpack v = a • unpack (a⁻¹ • v) := by
    rw [show a • unpack (a⁻¹ • v) = unpack (a • a⁻¹ • v) from rfl, smul_inv_smul₀ nz]
  rw [e, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, q, smul_smul]
  simp [a, sq]

def part (v : Space (W × M)) (w : W) : Space M :=
  WithLp.toLp 2 fun mi => v ((w,mi.1),mi.2)

/-- Every work slice lies in the original space. This describes the
product of that space with an unrestricted work register. -/
def withWork (P : Submodule ℂ (Space M)) (W : Type*) [Fintype W] :
    Submodule ℂ (Space (W × M)) where
  carrier := {v | ∀ w, part v w ∈ P}
  add_mem' hx hy w := P.add_mem (hx w) (hy w)
  zero_mem' _ := P.zero_mem
  smul_mem' a _ hv w := P.smul_mem a (hv w)

theorem length (x : Space M) : ‖x‖^2 = ∑ i, ‖x i‖^2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]

theorem full_work (hp : Calibrated P) : Calibrated (withWork P W) := by
  intro v mem unit
  have wts : ∑ w, ‖part v w‖^2 = 1 := by
    have n : ‖v‖^2 = 1 := by rw [unit, one_pow]
    simp only [length, Fintype.sum_prod_type] at n ⊢
    exact n
  have e : (unpack v)ᴴ * unpack v = ∑ w, (unpack (part v w))ᴴ * unpack (part v w) := by
    ext i j
    rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    rfl
  rw [e]
  simp only [homogeneous hp _ (mem _), ← Finset.sum_smul, ← Complex.ofReal_sum, wts,
    Complex.ofReal_one, one_smul]

end
end BinaryRecord
