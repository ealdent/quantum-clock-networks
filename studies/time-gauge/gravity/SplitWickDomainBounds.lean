import SplitWickDomainBessel

/-! # Uniform control on a bounded number of varying creation modes -/
noncomputable section
namespace ADM.SplitWick.Domain
open Grid Wave MvPolynomial
set_option maxHeartbeats 800000
variable {σ : Type}

theorem count_terms (S : Finset σ) (E : Finset (σ →₀ ℕ))
    (hs : ∀ e ∈ E, e.support ⊆ S) (hd : ∀ e ∈ E, size e = 10) :
    E.card ≤ 11^S.card := by
  classical
  let restrict : (↥E) → (↥S) → Fin 11 := fun e i =>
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

theorem eval_small (P : MvPolynomial σ ℂ) (hp : TwoDegrees P) (z : σ → ℂ)
    (S : Finset σ) (hs : ∀ i ∉ S, z i = 0) {K : ℕ} (hk : S.card ≤ K)
    {M δ : ℝ} (hd : 0 ≤ δ) (hz : ∀ i, ‖z i‖ ≤ M)
    (hc : ∀ e : σ →₀ ℕ, e.support ⊆ S → size e = 10 → ‖coeff e (topTen P)‖ ≤ δ) :
    ‖eval z (topTen P)‖ ≤ 11^K * (δ * M^10) := by
  classical
  let Q := topTen P
  let E := Q.support.filter (fun e => e.support ⊆ S)
  have he : ∀ e ∈ E, size e = 10 := fun e h => hp.size_eq e (Finset.mem_filter.mp h).1
  have hj : ∀ e ∈ E, e.support ⊆ S := fun _ h => (Finset.mem_filter.mp h).2
  have hcount : (E.card:ℝ) ≤ 11^K := by
    exact_mod_cast (count_terms S E hj he).trans (Nat.pow_le_pow_right (by decide) hk)
  have heval : eval z Q = ∑ e ∈ E, coeff e Q * ∏ i ∈ e.support, z i ^ (e i) := by
    conv_lhs => rw [Q.as_sum,map_sum]
    simp only [eval_monomial,Finsupp.prod]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e h hn
    have : ¬ e.support ⊆ S := fun he => hn (Finset.mem_filter.mpr ⟨h,he⟩)
    obtain ⟨i,hi,hout⟩ := Finset.not_subset.mp this
    rw [Finset.prod_eq_zero hi (by rw [hs i hout,zero_pow (Finsupp.mem_support_iff.mp hi)]),mul_zero]
  change ‖eval z Q‖ ≤ _
  rw [heval]
  calc
    _ ≤ ∑ _e ∈ E, δ * M^10 := by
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

#print axioms count_terms
#print axioms eval_small
end ADM.SplitWick.Domain
