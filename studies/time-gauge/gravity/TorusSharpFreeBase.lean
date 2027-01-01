import TorusAntiWickPhysical
import TorusShearLiftWeak

/-! # The algebraic finite-particle core of the physical translation-neutral sector -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc neutral momentum ket ket_unit vacuum)
open NormalField (Op move)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

/-- All neutral configurations, including arbitrarily many balanced charged waves. -/
abbrev Occ := {μ : AllOcc // momentum μ = 0}
abbrev D := Occ →₀ ℂ

def e (μ : Occ) : D := Finsupp.single μ 1

def j : D →ₗ[ℂ] ↥neutral :=
  Finsupp.linearCombination ℂ fun μ : Occ => ket μ.val μ.property

def empty : Occ := ⟨0,rfl⟩
def ground : D := e empty

theorem j_e (μ : Occ) : j (e μ) = ket μ.val μ.property := by
  rw [j,e,Finsupp.linearCombination_single,one_smul]

theorem j_ground : j ground = vacuum := j_e empty

theorem j_e_unit (μ : Occ) : ‖j (e μ)‖ = 1 := by
  rw [j_e,ket_unit]

theorem inner_e (μ ν : Occ) : ⟪j (e μ),j (e ν)⟫_ℂ = if μ = ν then 1 else 0 := by
  rw [j_e,j_e]
  change ⟪basis AllMode μ.val,basis AllMode ν.val⟫_ℂ = _
  rw [orthonormal_iff_ite.mp (basis AllMode).orthonormal]
  simp [Subtype.val_inj]

theorem single_eq (μ : Occ) (c : ℂ) : Finsupp.single μ c = c • e μ := by
  rw [e,Finsupp.smul_single,smul_eq_mul,mul_one]

theorem inner_e_j (μ : Occ) (x : D) : ⟪j (e μ),j x⟫_ℂ = x μ := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,inner_add_right,hx,hy,Finsupp.add_apply]
  | single ν c =>
    rw [single_eq,map_smul,inner_smul_right,inner_e]
    simp [e,Finsupp.single_apply,eq_comm]

theorem j_injective : Function.Injective j := by
  intro x y h
  ext μ
  rw [← inner_e_j,← inner_e_j,h]

theorem j_dense : DenseRange j := by
  let K := LinearMap.range j
  have ho : Kᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    rw [Submodule.mem_bot]
    apply Subtype.ext
    apply lp.ext
    funext μ
    change v.val μ = 0
    by_cases h : momentum μ = 0
    · have he := (K.mem_orthogonal v).mp hv (j (e ⟨μ,h⟩)) ⟨_,rfl⟩
      rw [j_e] at he
      exact (basis_left μ v.val).symm.trans he
    · exact v.property μ h
  intro x
  change x ∈ closure (K : Set ↥neutral)
  rw [← Submodule.topologicalClosure_coe,← K.orthogonal_orthogonal_eq_closure,ho,
    Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

theorem op_ext {A B : Op D} (h : ∀ μ, A (e μ) = B (e μ)) : A = B := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single μ c => rw [single_eq,map_smul,map_smul,h]

/-- Adjointness on this common invariant domain. -/
def Adj (A B : Op D) : Prop :=
  ∀ x y, ⟪j (A x),j y⟫_ℂ = ⟪j x,j (B y)⟫_ℂ

theorem adj_of_e {A B : Op D}
    (h : ∀ μ ν, ⟪j (A (e μ)),j (e ν)⟫_ℂ = ⟪j (e μ),j (B (e ν))⟫_ℂ) : Adj A B := by
  intro x y
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add,inner_add_left,hx,hx']
  | single μ c =>
    rw [single_eq,map_smul,map_smul,map_smul,inner_smul_left,inner_smul_left]
    congr 1
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add,inner_add_right,hy,hy']
    | single ν d => simp only [single_eq,map_smul,inner_smul_right,h]

theorem Adj.flip {A B : Op D} (h : Adj A B) : Adj B A := by
  intro x y
  rw [← inner_conj_symm,← h,inner_conj_symm]

#print axioms j_injective
#print axioms j_dense
#print axioms adj_of_e

end ADM.Quantum.Sharp.Free
