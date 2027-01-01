import TorusCanonicalSingularProduct

/-! The launch cost is not summable on the three-dimensional lattice. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Escape
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open Pair (gain waveAngle)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

open Singular (clear quiet vacancy Vacates)
open Pair (left right wedge)
variable {s c t : ℝ} {A S : Finset Site} {i : Site} {μ : AllOcc}
  {x y : Space} {U : Motion} {n : ℕ}

variable {p : AllOcc → ℝ} {b : ℝ}

def cost (s c : ℝ) : ℝ := 1 + 64 * ((-4/c)*Real.exp (-s))^2

theorem cost_pos (s c : ℝ) : 0 < cost s c := by
  unfold cost
  positivity

theorem wedge_vacates : Vacates wedge := by
  intro i
  have h : Tendsto (fun n : ℕ => (n:ℝ)^5) atTop atTop :=
    (tendsto_pow_atTop (by decide : 5 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_gt_atTop (siteFreq i))] with n hn hi
  exact (Pair.wedge_freq hi).1.not_gt hn

theorem wedge_price (s c : ℝ) (n : ℕ) :
    (n:ℝ)^2 / cost s c ≤ ∑ i ∈ wedge n, price s c i := by
  by_cases hn : n = 0
  · subst n
    rw [Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_div]
    exact Finset.sum_nonneg fun i _ => (price_pos _ _ i).le
  have h₀ : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h₁ : 1 ≤ (n:ℝ)^10 := one_le_pow₀ h₀
  calc
    _ = (n:ℝ)^12 / (cost s c * (n:ℝ)^10) := by
      have := cost_pos s c
      field_simp
    _ = ∑ _i ∈ wedge n, 1 / (cost s c * (n:ℝ)^10) := by
      rw [Finset.sum_const,Pair.wedge_card,nsmul_eq_mul,Nat.cast_pow,mul_one_div]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => ?_
      apply one_div_le_one_div_of_le (by positivity)
      have he := pow_le_pow_left₀ (show 0 ≤ siteFreq i from (TensorForm.K_pos _).le) (Pair.wedge_freq hi).2 2
      unfold cost gain
      nlinarith only [h₁,mul_le_mul_of_nonneg_left he (sq_nonneg ((-4/c)*Real.exp (-s)))]

private theorem exp_price (s c : ℝ) (i : Site) :
    Real.exp (price s c i / 2) ≤ 1 + price s c i := by
  have h₀ := price_pos s c i
  have h₁ : price s c i ≤ 1 := by
    unfold price
    exact div_le_self zero_le_one (le_add_of_nonneg_right (by positivity))
  have he := Real.add_one_le_exp (-(price s c i / 2))
  rw [Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)] at he
  apply le_of_mul_le_mul_left _ (show 0 < -(price s c i / 2)+1 by linarith)
  exact he.trans (by nlinarith only [mul_nonneg h₀.le (sub_nonneg.mpr h₁)])

def decay (s c : ℝ) (n : ℕ) := Real.exp (-((n:ℝ)^2 / cost s c / 2))

theorem decay_zero (s c : ℝ) : Tendsto (decay s c) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((h.atTop_div_const (cost_pos s c)).atTop_div_const (by norm_num : 0 < (2:ℝ))))

theorem exponential (s c : ℝ) (n : ℕ) :
    1 ≤ decay s c n * ∏ i ∈ wedge n, (1 + price s c i) := by
  unfold decay
  rw [Real.exp_neg,inv_mul_eq_div,one_le_div (Real.exp_pos _)]
  refine le_trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (wedge_price s c n)
    (by norm_num : (0:ℝ) ≤ 2))) ?_
  rw [Finset.sum_div,Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) (fun i _ => exp_price s c i)


theorem wedge_mass (hn : ∀ μ, 0 ≤ p μ) (hp : HasSum p b)
    (h : ∀ i ∈ wedge n, Compares s c i p) :
    vacancy (wedge n) p ≤ decay s c n * b := by
  have hv : 0 ≤ vacancy (wedge n) p := tsum_nonneg fun μ => by split; exact hn μ; exact le_rfl
  have h₁ := mul_le_mul_of_nonneg_right (exponential s c n) hv
  rw [one_mul,mul_assoc] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left (product_bound hn hp h) (Real.exp_pos _).le)

/-- Even imposing the weak, diagonal comparison outside a fixed finite set
forces the entire summable law to have zero mass. -/
theorem no_mass (hn : ∀ μ, 0 ≤ p μ) (hp : HasSum p b)
    (h : ∀ i ∉ S, Compares s c i p) : b = 0 := by
  have hi : b ≤ (0:ℝ) * b := by
    refine le_of_tendsto_of_tendsto (wedge_vacates.vacancy_limit hn hp)
      ((decay_zero s c).mul_const b) ?_
    filter_upwards [wedge_vacates.avoids S] with n hS
    exact wedge_mass hn hp fun i hi => h i fun hs => Finset.disjoint_left.mp hS hs hi
  rw [zero_mul] at hi
  exact le_antisymm hi (by rw [←hp.tsum_eq]; exact tsum_nonneg hn)

theorem no_prepared (h : ∀ i ∉ S, Prepared s c i y) : y = 0 := by
  have h₁ : ‖y‖^2 = 0 := no_mass (s:=s) (c:=c) (S:=S)
    (fun _ => sq_nonneg _) (fock_mass y) h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h₁)

#print axioms no_prepared
#print axioms wedge_price
#print axioms decay_zero
#print axioms exponential

end ADM.Quantum.Osgood.Quadratic.Canonical.Escape
