import DeSitterPhysicalBalance

/-! # Physical excitations with nonzero charges at separate tensor sites -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector)
variable (e : Catalog) (a : TensorForm.Ray)

def left := e.symm (a,0)
def right := e.symm (a,1)

theorem separate : left e a ≠ right e a := by simp [left,right]

def pair : Pattern := Finsupp.single (left e a) (1,0) + Finsupp.single (right e a) (0,1)

theorem pair_left : pair e a (left e a) = (1,0) := by
  simp [pair,(separate e a).symm]

theorem pair_right : pair e a (right e a) = (0,1) := by
  simp [pair,separate e a]

theorem pair_support : (pair e a).support = {left e a, right e a} := by
  ext i
  by_cases hi : i = left e a
  · subst i; simp [Finsupp.mem_support_iff,pair_left,Prod.ext_iff]
  by_cases hj : i = right e a
  · subst i; simp [Finsupp.mem_support_iff,pair_right,Prod.ext_iff]
  simp [Finsupp.mem_support_iff,hi,hj,pair]

def balancedPair : Balanced e := by
  refine ⟨pair e a,?_⟩
  funext j
  rw [momentum,pair_support,Finset.sum_pair (separate e a)]
  simp only [weight,pair_left,pair_right]
  simp [left,right]

def excitation : fixed e := ket e (balancedPair e a)

theorem excitation_orthonormal : Orthonormal ℂ (excitation e) := by
  apply (orthonormal e).comp (balancedPair e)
  intro b d he
  have h : pair e b = pair e d := congrArg Subtype.val he
  have hm : left e b ∈ (pair e d).support := by rw [← h,pair_support]; simp
  simp only [pair_support,Finset.mem_insert,Finset.mem_singleton,left,right,
    e.symm.injective.eq_iff,Prod.mk.injEq] at hm
  exact hm.elim And.left And.left

/-- Infinitely many orthogonal states survive. In each one the two circular
polarizations carry opposite, separately detectable translation charges. -/
theorem flips : ∃ θ : ℕ → ℝ, Physical.rotate θ (excitation e a).val =
    -(excitation e a).val := by
  refine ⟨Pi.single (right e a) π,?_⟩
  change Physical.rotate _ (vector (pair e a)) = -vector (pair e a)
  rw [rotate_vector,pair_support,Finset.sum_pair (separate e a),pair_left,pair_right]
  simp [separate e a,Circular.charge,Weyl.phase,Complex.exp_pi_mul_I]

theorem independent_rotations_too_strong :
    ∃ x : fixed e, ‖x‖ = 1 ∧ ∃ θ, Physical.rotate θ x.val ≠ x.val := by
  let b := coordinate 0
  have hn : ‖excitation e b‖ = 1 := (excitation_orthonormal e).1 b
  obtain ⟨θ,hθ⟩ := flips e b
  refine ⟨excitation e b,hn,θ,?_⟩
  rw [hθ]
  intro he
  have hz : (2:ℂ) • (excitation e b).val = 0 := by
    rw [two_smul,← sub_neg_eq_add,he,sub_self]
  have hn' : (excitation e b).val = 0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
  change ‖(excitation e b).val‖ = 1 at hn
  rw [hn',norm_zero] at hn
  exact zero_ne_one hn

#print axioms balancedPair
#print axioms excitation_orthonormal
#print axioms flips
#print axioms independent_rotations_too_strong

end ADM.Quantum.HJ.Flow.DeSitter.Torus
