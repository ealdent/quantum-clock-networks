import Formal.ClockOverlapNames

/-! A nonzero penalty for inconsistent signs. For each choice of one
cut the sum of signed differences is twice the amplitude at that cut.
Cauchy and a sum over all cuts give a size-dependent lower bound. -/
noncomputable section
namespace ClockNetwork.Overlap
open Finset Resident
variable {V : Type} [Fintype V]

def mismatch (e : V ≃ V) (s : V → Bool) (u : V → ℂ) (v : V) :=
  u v - sign (s v) * u (e v)

def tension (e : V ≃ V) (s : V → Bool) (u : V → ℂ) := Law.mass (mismatch e s u)

theorem tension_nn (e : V ≃ V) (s : V → Bool) (u : V → ℂ) :
    0 ≤ tension e s u := Law.positive_mass _

theorem cauchy (z : V → ℂ) :
    Complex.normSq (∑ v, z v) ≤ Fintype.card V * Law.mass z := by
  have q := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ z) 2
  have b := sum_mul_sq_le_sq_mul_sq univ (fun _ : V => (1:ℝ)) (fun v => ‖z v‖)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at b
  simpa only [Law.mass, Complex.sq_norm] using q.trans b

variable {e : V ≃ V} {s : V → Bool} (h : Single e) (odd : loop s = -1)
include h odd

theorem around (a : V) (u : V → ℂ) :
    ∃ g : V → Bool, (∑ v, sign (g v) * mismatch e s u v) = 2 * u (e a) := by
  classical
  obtain ⟨g,p,k⟩ := cut h s a (s a)
  have mis := residual e s g a k
  rw [odd,rename,p] at mis
  have x : g (e a) = true := by
    cases b : g (e a)
    · rw [b] at mis
      simp at mis
      norm_num at mis
    · rfl
  let f (v : V) := sign (g v) * u v
  refine ⟨fun v => !g v,?_⟩
  have step (v : V) :
      sign (!g v) * mismatch e s u v =
        (f (e v) - f v) + if v = a then 2 * u (e a) else 0 := by
    by_cases eq : v = a
    · subst v
      simp only [f,mismatch,p,x,if_true,sign_true]
      cases s a <;> simp <;> ring
    · simp only [f,mismatch,k v eq,if_neg eq]
      cases g v <;> cases s v <;> simp <;> ring
  simp only [step,sum_add_distrib,sum_sub_distrib,Equiv.sum_comp e f]
  simp

theorem at_one (a : V) (u : V → ℂ) :
    4 * Complex.normSq (u (e a)) ≤ Fintype.card V * tension e s u := by
  obtain ⟨g,q⟩ := around h odd a u
  have r := cauchy (fun v => sign (g v) * mismatch e s u v)
  rw [q,Complex.normSq_mul,show Complex.normSq 2 = 4 by norm_num [Complex.normSq_apply]] at r
  simpa only [Law.mass,tension,Complex.normSq_mul,norm_sign,one_mul] using r

theorem gap (u : V → ℂ) :
    4 * Law.mass u ≤ (Fintype.card V : ℝ)^2 * tension e s u := by
  have r := sum_le_sum (s := univ) fun v _ => at_one h odd v u
  rw [← mul_sum,Equiv.sum_comp e (fun v => Complex.normSq (u v)),sum_const,card_univ,
    nsmul_eq_mul,← mul_assoc,← sq] at r
  exact r

end ClockNetwork.Overlap
