import ModularTime.ComplexOrders

noncomputable section
namespace ModularTime.Three
open Set Complex
open scoped ComplexConjugate InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {J : Type*}
attribute [local instance] realH

variable [CompleteSpace H] [CompleteSpace K] {A : Questions J H} {B : Questions J K} {e : J}

def mix (c : ℝ) (x : ℂ) := ((1+c)/2:ℝ) • x + ((1-c)/2:ℝ) • conj x

/-- A single mixture weight for every ordered amplitude, and every
classical record fixed. The rival need not carry a Hamiltonian. -/
theorem three_tomography
    (visible : ∀ x, (∀ i, ⟪A.lab.v i,x⟫_ℝ = 0) → ∃ c : ℝ, x = c • (I • A.g))
    (active : ∀ i, i ≠ e → ∃ j, Edge A.lab (I • A.g) i j)
    (connected : ∃ r, r ≠ e ∧ ∀ i, i ≠ e →
        Relation.ReflTransGen (Edge A.lab (I • A.g)) r i)
    (data : Same A.lab B.lab e) :
    ∃ c : ℝ, |c| ≤ 1 ∧ ∀ l : List (J × Bool),
      ‖run A.lab l‖^2 = ‖run B.lab l‖^2 ∧ B.amp l = mix c (A.amp l) := by
  have r : Rich A.lab (I • A.g) e := ⟨visible,A.anti,active,connected⟩
  obtain ⟨c,h,q⟩ := scalar r data (by rw [norm_smul,norm_I,A.unit,mul_one])
    (I • B.g) (by rw [norm_smul,norm_I,B.unit,mul_one]) B.diag
  refine ⟨c,h,fun l => ⟨all_lengths r data l,?_⟩⟩
  obtain ⟨p,k⟩ := q l
  rw [imaginary,imaginary] at k
  rw [real_inner_comm,real_inner_comm A.lab.g (run A.lab l),
    real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ] at p
  change (B.amp l).re = (A.amp l).re at p
  change (B.amp l).im = c*(A.amp l).im at k
  apply Complex.ext <;>
    simp only [mix,Complex.real_smul,add_re,add_im,re_ofReal_mul,im_ofReal_mul,
      conj_re,conj_im,p,k] <;> ring

theorem cost (c : ℝ) (x : ℂ) :
    1 - ‖mix c x‖^2 = 1 - ‖x‖^2 + (1-c^2)*x.im^2 := by
  rw [← normSq_eq_norm_sq,← normSq_eq_norm_sq,normSq_apply,normSq_apply]
  simp only [mix,Complex.real_smul,add_re,add_im,re_ofReal_mul,im_ofReal_mul,
      conj_re,conj_im]
  ring
end ModularTime.Three
