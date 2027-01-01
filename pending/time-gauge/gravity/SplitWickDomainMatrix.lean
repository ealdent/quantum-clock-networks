import SplitWickDomainScale

/-! # Ten new quanta leave the input factors unchanged -/
noncomputable section
namespace ADM.SplitWick.Domain
open Grid Wave MvPolynomial
set_option maxHeartbeats 750000
variable {σ β κ : Type}

def Fresh (d n : σ →₀ ℕ) : Prop := ∀ i, d i ≠ 0 → n i = 0

/-- The only possible term from the exponential kernel copies the entire
old occupation to the left. There are no degrees left for a different match. -/
private theorem match_forced {P : BiPoly σ} (hp : TwoDegrees P)
    {d : σ →₀ ℕ} (hd : size d = 10) (m : σ →₀ ℕ) {n : σ →₀ ℕ} (hn : Fresh d n)
    (k : σ →₀ ℕ) (hk : k.sumElim k ≤ (m+d).sumElim n)
    (hc : (m+d).sumElim n - k.sumElim k ∈ P.support) : m = k ∧ n = k := by
  have hk' : k ≤ n := fun i => hk (Sum.inr i)
  have hk'' : k ≤ m := by
    intro i
    by_cases hi : d i = 0
    · have h : k i ≤ (m+d) i := hk (Sum.inl i)
      simpa [hi] using h
    exact ((hk' i).trans_eq (hn i hi)).trans (Nat.zero_le _)
  have he : (m+d).sumElim n - k.sumElim k = ((m-k)+d).sumElim (n-k) := by
    ext i
    cases i with
    | inl j =>
      simp only [Finsupp.tsub_apply,Finsupp.sumElim_inl,Finsupp.add_apply]
      have := hk'' j
      omega
    | inr j => rfl
  have hh := hp.support_size _ hc
  rw [he,size_pair,size_add,hd] at hh
  have ha := (size_zero (m-k)).mp (by omega)
  have hb := (size_zero (n-k)).mp (by omega)
  exact ⟨le_antisymm (tsub_eq_zero_iff_le.mp ha) hk'',le_antisymm (tsub_eq_zero_iff_le.mp hb) hk'⟩

theorem kernel_new [DecidableEq σ] {P : BiPoly σ} (hp : TwoDegrees P)
    {d : σ →₀ ℕ} (hd : size d = 10) (m : σ →₀ ℕ) {n : σ →₀ ℕ} (hn : Fresh d n) :
    coeff ((m+d).sumElim n) (P * kernel (below_finite (m+d)).toFinset) =
      if m = n then coeff (d.sumElim 0) P * (weight m:ℂ)⁻¹ else 0 := by
  classical
  have hmem : m ∈ (below_finite (m+d)).toFinset :=
    (below_finite (m+d)).mem_toFinset.mpr (show m ≤ m+d from le_self_add)
  rw [kernel,Finset.mul_sum,coeff_sum,Finset.sum_eq_single_of_mem m hmem]
  · by_cases he : m = n
    · subst n
      have hr : (m+d).sumElim m = (d.sumElim (0:σ →₀ ℕ)) + m.sumElim m := by
        ext i
        cases i <;> simp [add_comm]
      rw [if_pos rfl,hr,coeff_mul_monomial]
    rw [if_neg he,coeff_mul_monomial']
    split
    · rename_i hle
      rw [MvPolynomial.notMem_support_iff.mp (fun hc =>
        he (match_forced hp hd m hn m hle hc).2.symm),zero_mul]
    rfl
  intro k _ hk
  rw [coeff_mul_monomial']
  split
  · rename_i hle
    rw [MvPolynomial.notMem_support_iff.mp (fun hc =>
      hk (match_forced hp hd m hn k hle hc).1.symm),zero_mul]
  rfl

variable [DecidableEq β] [DecidableEq κ] {s : ℝ} {T : Finset β}
  {P : MvPolynomial (Label (↥T) κ) ℂ} {B : Form β κ}

def Reads (s : ℝ) (B : Form β κ) {T : Finset β} (P : MvPolynomial (Label (↥T) κ) ℂ) : Prop :=
  ∀ n m : (β × κ) →₀ ℕ, Covers T n → Covers T m → B (basis n) (basis m) = extract s T n m P

theorem Reads.new_particles (hb : Reads s B P) (hp : TwoDegrees P)
    {d : (β × κ) →₀ ℕ} (hd : size d = 10) (v : Poly β κ)
    (hf : ∀ n ∈ v.support, Fresh d n)
    (m : (β × κ) →₀ ℕ) (hm : m ∈ v.support)
    (hc : Covers T (m+d)) (ht : ∀ n ∈ v.support, Covers T n) :
    B (basis (m+d)) v = (Real.sqrt (weight (m+d)):ℂ) * coeff m v *
      coeff (d.sumElim 0) (substitute s T P) := by
  conv_lhs => rw [v.as_sum,map_sum]
  rw [Finset.sum_eq_single_of_mem m hm]
  · rw [monomial_basis,map_smul,smul_eq_mul,hb _ _ hc (ht _ hm),extract_apply,
      kernel_new (hp.subst s) hd m (hf _ hm),if_pos rfl]
    have hsq : (Real.sqrt (weight m):ℂ)^2 = (weight m:ℂ) := by
      rw [←Complex.ofReal_pow,Real.sq_sqrt (weight_pos m).le]
    have hz : (Real.sqrt (weight m):ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (weight_pos m)).ne'
    rw [←hsq]
    field_simp
  intro n hmem hne
  rw [monomial_basis,map_smul,smul_eq_mul,hb _ _ hc (ht _ hmem),extract_apply,
    kernel_new (hp.subst s) hd m (hf _ hmem),if_neg (Ne.symm hne),mul_zero,mul_zero]

#print axioms kernel_new
#print axioms Reads.new_particles
end ADM.SplitWick.Domain
