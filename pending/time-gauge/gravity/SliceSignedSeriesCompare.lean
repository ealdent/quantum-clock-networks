import SliceSignedSeriesBase

/-! # One summable comparison sequence with the leading power retained -/
noncomputable section
namespace ADM.Slice.Signed
open Filter Set Finset
open Endpoint (q halfSq Mean)
open scoped Topology
set_option maxHeartbeats 1000000

namespace Coeff
open Endpoint
variable {a b ρ K : ℝ}

private theorem leading_sum (hb : 0 < b) (ha : b < a)
    (hr : b ≤ a * ρ) (n : ℕ) :
    (∑ k ∈ range (n+1), c k * c (n-k) * a^k * b^(n-k)) ≤
      (∑ k ∈ range (n+1), c k * c (n-k) * (1:ℝ)^k * ρ^(n-k)) * a^n := by
  rw [sum_mul]
  refine sum_le_sum fun k hk => ?_
  have ha0 := hb.trans ha
  have h0 := c_pos k
  have h1 := c_pos (n-k)
  have he : a^k * a^(n-k) = a^n :=
    (pow_add _ _ _).symm.trans (by rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))])
  calc
    _ ≤ c k * c (n-k) * a^k * (a * ρ)^(n-k) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hr _) (by positivity)
    _ = c k * c (n-k) * 1^k * ρ^(n-k) * (a^k * a^(n-k)) := by rw [mul_pow]; ring
    _ = _ := by rw [he]

theorem g_bound (hb : 0 < b) (ha : b < a)
    (hr : b ≤ a * ρ) (hK' : 1 ≤ K * halfSq 1 ρ) (n : ℕ) :
    g a b n ≤ K * g 1 ρ n * a^(n+2) := by
  have ha0 := hb.trans ha
  have hh : halfSq a b ≤ K * halfSq 1 ρ * a^2 := by
    apply le_trans _ (le_mul_of_one_le_left (sq_nonneg _) hK')
    exact pow_le_pow_left₀ (half_pos (sub_pos.mpr ha)).le (by linarith only [ha0,hb]) _
  unfold g
  refine (mul_le_mul hh (leading_sum hb ha hr n) ?_
    (mul_nonneg (zero_le_one.trans hK') (sq_nonneg _))).trans_eq ?_
  · exact sum_nonneg fun k _ => by have := c_pos k; have := c_pos (n-k); positivity
  · rw [pow_add]
    ring

theorem d_bound (hb : 0 < b) (ha : b < a) (hρ : 0 < ρ)
    (hr : b ≤ a * ρ) (hK : 2 ≤ K) (hK' : 1 ≤ K * halfSq 1 ρ) (n : ℕ) :
    |d a b n| ≤ (K * |d 1 ρ n|) * a^n := by
  match n with
  | 0 => simpa [d] using (show 1 ≤ K by linarith)
  | 1 =>
    rw [d,d,pow_one,abs_of_neg (by linarith : -(a+b)/2 < 0),
      abs_of_neg (by linarith : -(1+ρ)/2 < 0)]
    have hk : 1 ≤ K * (-(-(1+ρ)/2)) :=
      le_trans (by linarith : (1:ℝ) ≤ 2*(-(-(1+ρ)/2)))
        (mul_le_mul_of_nonneg_right hK (by linarith))
    exact le_trans (by linarith : -(-(a+b)/2) ≤ a)
      (le_mul_of_one_le_left (hb.trans ha).le hk)
  | n+2 =>
    have hp : 0 ≤ g 1 ρ n := by
      unfold g halfSq
      apply mul_nonneg (sq_nonneg _)
      exact sum_nonneg fun k _ => by have := c_pos k; have := c_pos (n-k); positivity
    rw [d,d,abs_div,abs_div,abs_neg,abs_neg,abs_of_nonneg (g_nonneg hb.le ha.le n),
      abs_of_nonneg hp,abs_of_pos (by positivity : 0 < ((n:ℝ)+1)*(n+2)),
      ← mul_div_assoc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (g_bound hb ha hr hK' n) (by positivity)

#print axioms g_bound
#print axioms d_bound

end Coeff

namespace Band

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] (p : Band Ω) (m : Mean Ω)

/-- Compact separation makes one comparison band valid on the entire label
space, uniformly in the order of the coefficient. -/
theorem comparison (pk : Peak m p.a) (hb : ∀ ξ, 0 < p.b ξ) :
    ∃ ρ K : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < K ∧
      (∀ ξ n, |Endpoint.d (p.a ξ) (p.b ξ) n| ≤ K * |Endpoint.d 1 ρ n| * (p.a ξ)^n) ∧
      (∀ ξ n, Endpoint.g (p.a ξ) (p.b ξ) n ≤ K * Endpoint.g 1 ρ n * (p.a ξ)^(n+2)) := by
  obtain ⟨ξ,_,_⟩ := pk.attained
  let f : Ω → ℝ := fun ω => p.b ω / p.a ω
  have hf : Continuous f := p.b.continuous.div p.a.continuous (fun ω => (pk.pos ω).ne')
  obtain ⟨ω,_,hmax⟩ := isCompact_univ.exists_isMaxOn (Set.nonempty_of_mem (mem_univ ξ))
    hf.continuousOn
  let ρ := f ω
  have hρ : 0 < ρ := div_pos (hb ω) (pk.pos ω)
  have h₁ : ρ < 1 := (div_lt_one (pk.pos ω)).mpr (p.gap ω)
  have hr (η : Ω) : p.b η ≤ p.a η * ρ := by
    rw [mul_comm]
    exact (div_le_iff₀ (pk.pos η)).mp (hmax (mem_univ η))
  have hh : 0 < halfSq 1 ρ := sq_pos_of_pos (half_pos (sub_pos.mpr h₁))
  let K := 2 + (halfSq 1 ρ)⁻¹
  have hK : 2 ≤ K := le_add_of_nonneg_right (inv_nonneg.mpr hh.le)
  have hK' : 1 ≤ K * halfSq 1 ρ := by
    unfold K
    rw [add_mul,inv_mul_cancel₀ hh.ne']
    linarith
  exact ⟨ρ,K,hρ,h₁,by linarith,fun η =>
    Coeff.d_bound (hb η) (p.gap η) hρ (hr η) hK hK',fun η =>
    Coeff.g_bound (hb η) (p.gap η) (hr η) hK'⟩

#print axioms comparison

end Band
end ADM.Slice.Signed
