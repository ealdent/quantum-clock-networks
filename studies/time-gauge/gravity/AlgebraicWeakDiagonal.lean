import AlgebraicForward

/-! # A single real, diagonal obstruction with strictly positive lapses

Only additivity of the first slot and complex linearity of the second
are used in recovering the annihilator condition. In particular no
Hermiticity or positivity of the limiting pairing is required.
-/
noncomputable section
namespace ADM.Quantum.Algebraic.Weak
open TorusSpace Wheeler HJ
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 200000

variable {σ : ℂ →+* ℂ} (F : Wave →ₛₗ[σ] Wave →ₗ[ℂ] ℂ)

def target (N M : R) (p q : Wave) : ℂ := Complex.I * F p (S N M q)

private def A := H (Interaction.const 0) 0

private theorem as_bracket (N M : R) (p q : Wave) :
    target F N M p q = F p (br (A N) (A M) q) := by
  rw [target,A,brackets_ADM (Interaction.const 0) 0 N M,LinearMap.smul_apply,map_smul,smul_eq_mul]

theorem target_swap (N M : R) (p q : Wave) : target F M N p q = -target F N M p q := by
  rw [as_bracket,as_bracket,br_apply,br_apply,map_sub,map_sub,neg_sub]

private theorem left_difference (N M : R) (p : Wave) :
    target F N M p p = target F (N + (N^2+1)) M p p - target F (N^2+1) M p p := by
  simp only [as_bracket,A]
  rw [forward_difference (Interaction.const 0) 0 N]
  simp only [br_apply,LinearMap.sub_apply,map_sub]
  abel

private theorem diagonal_all
    (h : ∀ N M, Forward N → Forward M → ∀ p, (target F N M p p).re = 0)
    (N M : R) (p : Wave) : (target F N M p p).re = 0 := by
  have k (L : R) (hl : Forward L) : (target F M L p p).re = 0 := by
    rw [left_difference,Complex.sub_re,h _ _ (forward_pair M).1 hl,
      h _ _ (forward_pair M).2 hl,sub_zero]
  rw [left_difference,Complex.sub_re,target_swap F M,target_swap F M,Complex.neg_re,
    Complex.neg_re,k _ (forward_pair N).1,k _ (forward_pair N).2,sub_self]

/-- The real diagonal tests at ordered pairs of forward lapses suffice,
even if only one sign inequality is known. -/
theorem dissipative_zero
    (h : ∀ N M, Forward N → Forward M → ∀ p, (target F N M p p).re ≤ 0) : F = 0 := by
  have d := diagonal_all F (fun N M hn hm p => by
    have e := h M N hm hn p
    rw [target_swap,Complex.neg_re,neg_nonpos] at e
    exact le_antisymm (h N M hn hm p) e)
  apply annihilates_form F
  intro N M p hp q
  have a (w : Wave) : (target F N M p w).re = 0 := by
    have e : target F N M (p+w) (p+w) = target F N M p w + target F N M w w := by
      simp only [target,map_add,hp,zero_add,LinearMap.add_apply,mul_add]
    have k := d N M (p+w)
    rwa [e,Complex.add_re,d N M w,add_zero] at k
  have b := a (Complex.I • q)
  have e := a q
  rw [target,map_smul,map_smul,smul_eq_mul,← mul_assoc,Complex.I_mul_I,neg_one_mul,
    Complex.neg_re,neg_eq_zero] at b
  rw [target,Complex.I_mul_re,neg_eq_zero] at e
  exact Complex.ext b e

/-- One ordered pair and one diagonal wave force a fixed, strictly
positive error floor for every dissipative or skew approximation.
The signed version also quantifies the necessary symmetry defect. -/
theorem finite_obstruction (hF : F ≠ 0) :
    ∃ (N M : R) (p : Wave) (ε : ℝ), Forward N ∧ Forward M ∧ 0 < ε ∧
      (∀ z : ℂ, ε ≤ ‖z - target F N M p p‖ + z.re) ∧
      (∀ z : ℂ, z.re ≤ 0 → ε ≤ ‖z - target F N M p p‖) := by
  have k : ¬ ∀ N M, Forward N → Forward M → ∀ p, (target F N M p p).re ≤ 0 :=
    fun e => hF (dissipative_zero F e)
  push_neg at k
  obtain ⟨N,M,hn,hm,p,hp⟩ := k
  let w := target F N M p p
  have e (z : ℂ) : w.re ≤ ‖z - w‖ + z.re := by
    have a := Complex.re_le_norm (w-z)
    rwa [Complex.sub_re,norm_sub_rev,sub_le_iff_le_add] at a
  exact ⟨N,M,p,w.re,hn,hm,hp,e,fun z hz => (e z).trans (add_le_of_nonpos_right hz)⟩

#print axioms target_swap
#print axioms dissipative_zero
#print axioms finite_obstruction
end ADM.Quantum.Algebraic.Weak
