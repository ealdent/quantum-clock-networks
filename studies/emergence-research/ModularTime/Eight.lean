import ModularTime.TwoRates

/-! Two different spectra with the same eight equally weighted
readings and any chosen populations. A stationary mean with three
different eigenvalues can therefore be held fixed. -/
namespace ModularTime.Eight
open Real Finset Returns
open scoped ComplexConjugate
noncomputable section
variable {t s : ℝ}

abbrev Bit := Bool
abbrev Index := Bit × Bit × Bit

def u (p q : ℤ) := π*(p+q/√2)
def v (p q : ℤ) := π*(-p+q/√2)
def fst (i : Index) : ℤ := i.1.toNat + (i.2.2.toNat : ℤ)
def snd (i : Index) : ℤ := i.2.1.toNat + 2*(i.2.2.toNat : ℤ)
def T (i : Index) := u (fst i) (snd i)
def S (i : Index) := v (fst i) (snd i)

theorem equal : pair (√2) t = pair (-√2) s ↔
    ∃ p q : ℤ, t = u p q ∧ s = v p q := by
  have n : √(2:ℝ) ≠ 0 := by positivity
  unfold pair u v
  rw [Prod.mk.injEq,period,period]
  constructor
  · rintro ⟨⟨p,a⟩,⟨q,b⟩⟩
    refine ⟨p,q,?_,?_⟩
    · field_simp
      linear_combination √2*a/2 + b/2
    field_simp
    linear_combination -√2*a/2 + b/2
  rintro ⟨p,q,rfl,rfl⟩
  exact ⟨⟨p,by ring⟩,⟨q,by field_simp;ring⟩⟩

theorem match_all (i : Index) : pair (√2) (T i) = pair (-√2) (S i) :=
  equal.mpr ⟨_,_,rfl,rfl⟩

def cube (a b c : ℝ) (i : Index) : ℝ :=
  (if i.1 then a else 0)+(if i.2.1 then b else 0)+(if i.2.2 then c else 0)

theorem expand (i : Index) : T i = cube π (π/√2) (π*(1+√2)) i := by
  have q := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have r : 2/√(2:ℝ) = √2 := by
    rw [div_eq_iff (by positivity)]
    linarith
  obtain ⟨a,b,c⟩ := i
  cases a <;> cases b <;> cases c <;> norm_num [T,u,fst,snd,cube,r] <;> field_simp <;>
    ring_nf <;> simp [q] <;> ring

theorem product (f a b c : ℝ) :
    ∑ i : Index, phase (f*cube a b c i) =
      (1+phase (f*a))*(1+phase (f*b))*(1+phase (f*c)) := by
  have z : phase 0 = 1 := by simp [phase]
  simp [Fintype.sum_prod_type,cube,mul_add,phase_add,z]
  ring

theorem moments {f : ℝ} (h : f = 1 ∨ f = √2 ∨ f = √2-1) :
    ∑ i, phase (f*T i) = 0 := by
  have z : phase π = -1 := Complex.exp_pi_mul_I
  simp_rw [expand]
  rw [product]
  rcases h with rfl|rfl|rfl
  · simp [z]
  · rw [mul_div_cancel₀ _ (by positivity : √(2:ℝ) ≠ 0)]
    simp [z]
  rw [show (√(2:ℝ)-1)*(π*(1+√2)) = π by
    linear_combination π*(sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]
  simp [z]

end
end ModularTime.Eight
