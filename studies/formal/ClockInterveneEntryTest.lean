import Formal.ClockInterveneClassify

/-! A complex coherence, in any direction in the complex plane,
forces a discrepancy on some binary test. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

variable {X : Type} [DecidableEq X] [Fintype X]

def rest (p q : X) : Table X := fun i j =>
  if i = j ∧ i ≠ p ∧ i ≠ q then 1 else 0

theorem rest_pos (p q : X) : Positive (rest p q) := by
  refine ⟨X,inferInstance,fun i k => if i ≠ p ∧ i ≠ q then diagOne i k else 0,?_⟩
  intro i j
  by_cases a : i ≠ p ∧ i ≠ q
  · by_cases b : j ≠ p ∧ j ≠ q
    · simp [rest,diagOne,a,b]
    simp [rest,a,b]
    grind
  simp [rest,a]

theorem block_binary {p q : X} (ne : p ≠ q) {z : ℂ} (n : ‖z‖ = 1/2) :
    Binary (block p q z) := by
  have c : diagOne - block p q z = block p q (-z) + rest p q := by
    funext i j
    simp only [Pi.sub_apply,Pi.add_apply,block,norm_neg,n,ofReal_div,ofReal_one,ofReal_ofNat,map_neg]
    have k : diagOne i j = diagAt p i j + diagAt q i j + rest p q i j := by
      simp only [diagOne,diagAt,rest]
      by_cases a : i = j
      · subst j
        by_cases b : i = p <;> by_cases d : i = q <;> simp_all
      have e (x : X) : ¬ (i = x ∧ j = x) := by grind
      simp [a,e]
    rw [k]
    ring
  exact ⟨block_pos ne z,by rw [c]; exact plus_pos (block_pos ne _) (rest_pos p q)⟩

theorem offset_weight (ρ : Table X) (p q : X) : weight ρ (offsetAt p q) = ρ q p := by
  simp [weight,offsetAt,ite_and]

theorem block_delta {ρ : Table X} (h : State ρ) (p q : X) (z : ℂ) :
    (weight ρ (block p q z)).re - (weight ρ (block p q (-z))).re =
    4 * (ρ p q * conj z).re := by
  have w : weight ρ (block p q z) - weight ρ (block p q (-z)) =
      2*z*weight ρ (offsetAt p q) + 2*conj z*weight ρ (offsetAt q p) := by
    simp only [weight,← sum_sub_distrib,block,map_neg,norm_neg,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [← sub_re,w,offset_weight,offset_weight,entry_symm h.gram q p]
  simp [mul_re,mul_im]
  ring

theorem close_entry {ρ σ : Table X} (s : State ρ) (r : State σ)
    {ε : ℝ} (h : Close ρ σ ε) (p q : X) (ne : p ≠ q) : ‖ρ p q - σ p q‖ ≤ ε := by
  let d := ρ p q - σ p q
  by_cases m : d = 0
  · have n : ‖(1/2:ℂ)‖ = 1/2 := by simp
    change ‖d‖ ≤ ε
    rw [m,norm_zero]
    exact (abs_nonneg _).trans (h _ (block_binary ne n))
  let u := d / (↑‖d‖ : ℂ)
  have n : ‖u / 2‖ = 1/2 := by simp [u,div_self (norm_ne_zero_iff.mpr m)]
  have a := h _ (block_binary ne n)
  have b := h _ (block_binary ne (show ‖-(u/2)‖ = 1/2 by rw [norm_neg,n]))
  have f : d * conj (u/2) = (↑‖d‖ : ℂ)/2 := by
    rw [map_div₀,map_ofNat,show conj u = conj d / ↑‖d‖ by simp [u],
      ← mul_div_assoc,← mul_div_assoc,mul_conj,normSq_eq_norm_sq,ofReal_pow,pow_two,
      mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr m))]
  have c := congrArg Complex.re f
  rw [div_ofNat_re,ofReal_re,show d = ρ p q - σ p q from rfl,sub_mul,sub_re] at c
  linarith [(abs_le.mp a).2,(abs_le.mp b).1,block_delta s p q (u/2),
    block_delta r p q (u/2)]

end ClockNetwork.Intervene.PairTest
