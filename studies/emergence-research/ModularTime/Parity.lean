import ModularTime.Signed

/-! Vanishing of all seven nonconstant characters of Z/2 × Z/4. -/
namespace ModularTime.Eight
open Real Finset Returns
open scoped ComplexConjugate
noncomputable section
variable {J : Type*} [Fintype J]

local notation "ι" => Complex.I
theorem count_four (q : ℤ) :
    1 + (-1:ℂ)^q + ι^q + (-ι)^q = if ι^q = 1 then 4 else 0 := by
  have a : (ι^q)^2 = (-1:ℂ)^q := by
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,Complex.I_sq]
  have b : (-ι)^q = (-1:ℂ)^q * ι^q := by rw [← mul_zpow,neg_one_mul]
  rw [b]
  rcases sign q with t|t
  · rw [t] at a
    rcases sq_eq_one_iff.mp a with r|r <;> norm_num [t,r]
  have e : ι^q ≠ 1 := by
    intro g
    rw [t,g] at a
    norm_num at a
  rw [if_neg e,t]
  ring

theorem count_eight (p q : ℤ) :
    (1+(-1:ℂ)^p)*(1+(-1:ℂ)^q+ι^q+(-ι)^q) =
    (8:ℂ)*(if (-1:ℂ)^p = 1 ∧ ι^q = 1 then 1 else 0) := by
  rw [count_four]
  rcases sign p with h|h <;> by_cases t : ι^q = 1 <;> norm_num [h,t]

theorem unsigned (a b : J → ℤ) (trans : Transcendental ℤ base)
    (h : signed (fun j => b j - a j) (fun j => 2*a j-b j) base = 0)
    {z : ℂ} (nz : z ≠ 0) (sq : z^2 = -1) : ∑ i, z^b i = 0 := by
  rw [← vanish trans _ _ h nz]
  refine sum_congr rfl fun j _ => ?_
  have r : z^(2:ℤ) = -1 := by rw [show (2:ℤ) = ↑(2:ℕ) by norm_num,zpow_natCast];exact sq
  rw [← r,← zpow_mul,← zpow_add₀ nz,show 2*(b j-a j)+(2*a j-b j) = b j by ring]

theorem eight_dvd (trans : Transcendental ℤ base) (p q : J → ℤ)
    (a : signed p q base = 0) (b : signed q (fun i => 2*p i) base = 0)
    (c : signed (fun j => q j-p j) (fun j => 2*p j-q j) base = 0) :
    8 ∣ Fintype.card J := by
  classical
  let C (i : J) := (-1:ℂ)^p i = 1 ∧ ι^q i = 1
  have A : ∑ i, (-1:ℂ)^p i = 0 := by
    simpa [signed] using (vanish trans p q a one_ne_zero)
  have B : ∑ i, (-1:ℂ)^q i = 0 := by
    simpa [signed] using (vanish trans _ _ b one_ne_zero)
  have m := unsigned p q trans c Complex.I_ne_zero Complex.I_sq
  have n := unsigned p q trans c (neg_ne_zero.mpr Complex.I_ne_zero) (by simp)
  have d := vanish trans p q a (by norm_num : (-1:ℂ) ≠ 0)
  have f := vanish trans p q a Complex.I_ne_zero
  have g := vanish trans p q a (neg_ne_zero.mpr Complex.I_ne_zero)
  unfold signed at d f g
  have e : (Fintype.card J : ℂ) = 8*(univ.filter C).card := by
    have z := Finset.sum_congr (s₁ := univ) (s₂ := univ) rfl
      (fun i (_ : i ∈ univ) => count_eight (p i) (q i))
    simp only [mul_add,add_mul,one_mul,mul_one,Finset.sum_add_distrib,
      A,B,m,n,d,f,g,sum_const,card_univ,nsmul_eq_mul,add_zero,
      ← mul_sum,Finset.sum_boole] at z
    simpa [C] using z
  exact ⟨(univ.filter C).card, by exact_mod_cast e⟩

/-- The lower bound needs a classical transcendence fact. The
matching eight-reading construction does not. -/
theorem divisibility (trans : Transcendental ℤ base) (t s : J → ℝ)
    (same : ∀ i, pair (√2) (t i) = pair (-√2) (s i))
    (zero₁ : ∑ i, phase (t i) = 0)
    (zero₂ : ∑ i, phase (√2*t i) = 0)
    (zero₃ : ∑ i, phase ((√2-1)*t i) = 0) :
    8 ∣ Fintype.card J := by
  choose p q f _ using fun i => equal.mp (same i)
  simp_rw [f,wave] at zero₁
  simp_rw [f,wave'] at zero₂
  simp_rw [f,wave''] at zero₃
  exact eight_dvd trans p q zero₁ zero₂ zero₃

end
end ModularTime.Eight
