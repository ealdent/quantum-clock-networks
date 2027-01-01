import SplitWickDomainEscape

/-! # Two new quanta in a homogeneous quadratic Wick polynomial -/
noncomputable section
namespace ADM.SplitWick.Domain.Spatial
open TorusSpace SplitADM Grid Wave
open Wave.Cube (Frequency)
open Filter Topology
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

open MvPolynomial
variable {σ β κ : Type}

def Quadratic (P : MvPolynomial σ ℂ) : Prop := dilate P = (4:ℂ) • P

theorem Quadratic.size_eq {P : MvPolynomial σ ℂ} (h : Quadratic P)
    (n : σ →₀ ℕ) (hn : n ∈ P.support) : size n = 2 := by
  have he := congrArg (coeff n) h
  rw [coeff_dilate,coeff_smul,smul_eq_mul] at he
  have hp := mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp hn) he
  have hr : (2:ℝ)^size n = 2^2 := by
    norm_num
    exact_mod_cast hp
  exact (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective hr

theorem Quadratic.subst {T : Finset β} {P : MvPolynomial (Label (↥T) κ) ℂ}
    (h : Quadratic P) (s : ℝ) : Quadratic (substitute s T P) := by
  rw [Quadratic,substitute_dilate,h,map_smul]

/-- The only possible term from the exponential kernel copies the entire
old occupation to the left. There are no degrees left for a different match. -/
private theorem match_forced {P : BiPoly σ} (hp : Quadratic P)
    {d : σ →₀ ℕ} (hd : size d = 2) (m : σ →₀ ℕ) {n : σ →₀ ℕ} (hn : Fresh d n)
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
  have hh := hp.size_eq _ hc
  rw [he,size_pair,size_add,hd] at hh
  have ha := (size_zero (m-k)).mp (by omega)
  have hb := (size_zero (n-k)).mp (by omega)
  exact ⟨le_antisymm (tsub_eq_zero_iff_le.mp ha) hk'',le_antisymm (tsub_eq_zero_iff_le.mp hb) hk'⟩

theorem kernel_new [DecidableEq σ] {P : BiPoly σ} (hp : Quadratic P)
    {d : σ →₀ ℕ} (hd : size d = 2) (m : σ →₀ ℕ) {n : σ →₀ ℕ} (hn : Fresh d n) :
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

theorem new_particles (hb : Reads s B P) (hp : Quadratic P)
    {d : (β × κ) →₀ ℕ} (hd : size d = 2) (v : Poly β κ)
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



theorem count_terms (S : Finset σ) (E : Finset (σ →₀ ℕ))
    (hs : ∀ e ∈ E, e.support ⊆ S) (hd : ∀ e ∈ E, size e = 2) :
    E.card ≤ 3^S.card := by
  classical
  let restrict : (↥E) → (↥S) → Fin 3 := fun e i =>
    ⟨e.val i,Nat.lt_succ_of_le ((le_size e.val i).trans_eq (hd e e.property))⟩
  have hi : Function.Injective restrict := by
    intro e f he
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    by_cases h : i ∈ S
    · exact congrArg Fin.val (congrFun he ⟨i,h⟩)
    rw [Finsupp.notMem_support_iff.mp (fun hi => h (hs e e.property hi)),
      Finsupp.notMem_support_iff.mp (fun hi => h (hs f f.property hi))]
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective restrict hi

theorem eval_small (P : MvPolynomial σ ℂ) (hp : Quadratic P) (z : σ → ℂ)
    (S : Finset σ) (hs : ∀ i ∉ S, z i = 0) {K : ℕ} (hk : S.card ≤ K)
    {M δ : ℝ} (hd : 0 ≤ δ) (hz : ∀ i, ‖z i‖ ≤ M)
    (hc : ∀ e : σ →₀ ℕ, e.support ⊆ S → size e = 2 → ‖coeff e P‖ ≤ δ) :
    ‖eval z P‖ ≤ 3^K * (δ * M^2) := by
  classical
  let E := P.support.filter (fun e => e.support ⊆ S)
  have he : ∀ e ∈ E, size e = 2 := fun e h => hp.size_eq e (Finset.mem_filter.mp h).1
  have hj : ∀ e ∈ E, e.support ⊆ S := fun _ h => (Finset.mem_filter.mp h).2
  have hcount : (E.card:ℝ) ≤ 3^K := by
    exact_mod_cast (count_terms S E hj he).trans (Nat.pow_le_pow_right (by decide) hk)
  have heval : eval z P = ∑ e ∈ E, coeff e P * ∏ i ∈ e.support, z i ^ (e i) := by
    conv_lhs => rw [P.as_sum,map_sum]
    simp only [eval_monomial,Finsupp.prod]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e h hn
    have : ¬ e.support ⊆ S := fun he => hn (Finset.mem_filter.mpr ⟨h,he⟩)
    obtain ⟨i,hi,hout⟩ := Finset.not_subset.mp this
    rw [Finset.prod_eq_zero hi (by rw [hs i hout,zero_pow (Finsupp.mem_support_iff.mp hi)]),mul_zero]
  rw [heval]
  calc
    _ ≤ ∑ _e ∈ E, δ * M^2 := by
      apply norm_sum_le_of_le
      intro e h
      rw [norm_mul,norm_prod]
      apply mul_le_mul (hc e (hj e h) (he e h)) _ (by positivity) hd
      rw [←he e h,size,←Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
        by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hz i) _
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcount (by positivity)


#print axioms Quadratic.size_eq
#print axioms Quadratic.subst
#print axioms kernel_new
#print axioms new_particles
#print axioms count_terms
#print axioms eval_small
end ADM.SplitWick.Domain.Spatial
