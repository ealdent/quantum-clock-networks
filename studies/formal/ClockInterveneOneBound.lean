import Formal.ClockInterveneFirstEnergy

/-! A state supported on energies zero and one can reach at most
1/2 + √2/4 in the fresh parity test. The inequality is homogeneous, so
it also applies to mixtures, instruments, and unread records. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site StillGround Complex Finset
open scoped ComplexConjugate

variable {g f : Vector}

theorem cross (g f : Vector) : conj (bracket g f) = bracket f g := by
  simp [bracket,map_sum,mul_comm]

theorem bracket_sum (g f u v : Vector) :
    bracket (g+f) (u+v) = bracket g u + bracket g v + bracket f u + bracket f v := by
  simp only [bracket,Pi.add_apply,map_add,mul_add,add_mul,sum_add_distrib]
  ring

theorem masses (a : device g = 0) (b : device f = f) :
    StillGround.mass (g+f) = StillGround.mass g + StillGround.mass f := by
  have h := bracket_sum g f g f
  rw [mass_eq, mass_eq, mass_eq, ← cross g f, orthogonal_energies a b] at h
  apply ofReal_injective
  simpa using h

theorem reflect_hermitian (g f : Vector) (e : Bool) :
    bracket (reflected e g) f = bracket g (reflected e f) := by
  let E : Bits ≃ Bits := ⟨reflectBits e, reflectBits e,involution e,involution e⟩
  simpa [bracket,reflected,E,involution] using
    E.sum_comp (fun x => conj (g x) * reflected e f x)

theorem physical_sum (g : Vector) (e : Bool) :
    (∑ x, dm g x (reflectBits e x)) = bracket (reflected e g) g := by
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem diagonal_terms (a : device g = 0) (b : device f = f) (e : Bool) :
    bracket (reflected e g) g = 0 ∧ bracket (reflected e f) f = 0 := by
  rw [← physical_sum, ← physical_sum]
  exact ⟨zero_strings (eigen_stationary (E := 0) (by simp [a])) e,
    zero_strings (eigen_stationary (E := 1) (by simp [b])) e⟩

theorem only_cross (a : device g = 0) (b : device f = f) (e : Bool) :
    (∑ x, dm (g+f) x (reflectBits e x)) =
      ((2 * (bracket (visible e g) f).re : ℝ) : ℂ) := by
  obtain ⟨s,t⟩ := diagonal_terms a b e
  rw [physical_sum,show reflected e (g+f) = reflected e g + reflected e f by rfl,
    bracket_sum,s,t,reflect_hermitian f g e,← cross (reflected e g) f,projected a b]
  simp [Complex.add_conj]

theorem arithmetic {u v t : ℝ} (a : 0 ≤ u) (b : 0 ≤ v)
    (h : |t| ≤ Real.sqrt (u/2) * Real.sqrt v) :
    |t| ≤ (u+v) * Real.sqrt 2 / 4 := by
  refine le_trans h ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt b, div_pow,
    mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [sq_nonneg (u-v)]

/-- This bound has no restriction to the encoded label subspace. -/
theorem one_bound (a : device g = 0) (b : device f = f) (i j : Bool) :
    |(born (dm (g+f)) (accept i j)).re - StillGround.mass (g+f)/2| ≤
      StillGround.mass (g+f) * Real.sqrt 2 / 4 := by
  have h : |(bracket (visible (i ^^ j) g) f).re| ≤
      Real.sqrt (StillGround.mass (visible (i ^^ j) g)) * Real.sqrt (StillGround.mass f) :=
    le_trans (Complex.abs_re_le_norm _) (cs_part _ _)
  rw [visible_mass a] at h
  have k := arithmetic (mass_nonneg _) (mass_nonneg _) h
  have tr : ∑ x, dm (g+f) x x = (StillGround.mass (g+f) : ℂ) :=
    by simp only [dm,StillGround.mass,mul_conj,ofReal_sum]
  rw [parity_rate, tr, only_cross a b, masses a b,div_eq_mul_inv,
    show (2:ℂ)⁻¹ = (↑((2:ℝ)⁻¹) : ℂ) by push_cast; rfl]
  cases i <;> simp [sign, mul_re, ofReal_im,ofReal_re] at k ⊢ <;>
    rw [abs_le] <;> constructor <;> linarith [(abs_le.mp k).1,(abs_le.mp k).2]

def oneCeiling := 1/2 + Real.sqrt 2/4

/-- A mixture or the sum of all unnormalized instrument branches.
Any outcome-dependent corrections preserving both energies are included. -/
theorem one_bound_sum {J : Type} [Fintype J] (g f : J → Vector)
    (a : ∀ k, device (g k) = 0) (b : ∀ k, device (f k) = f k)
    (n : ∑ k, StillGround.mass (g k + f k) = 1) (i j : Bool) :
    (∑ k, (born (dm (g k + f k)) (accept i j)).re) ≤ oneCeiling := by
  calc
    _ ≤ ∑ k, StillGround.mass (g k + f k) * oneCeiling := by
      refine sum_le_sum fun k _ => ?_
      unfold oneCeiling
      linarith only [(abs_le.mp (one_bound (a k) (b k) i j)).2]
    _ = _ := by rw [← sum_mul,n,one_mul]

end ClockNetwork.Intervene.Relay
