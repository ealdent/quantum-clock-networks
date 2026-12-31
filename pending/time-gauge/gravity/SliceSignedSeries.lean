import SliceSignedSeriesCompare

/-! # Signed mean series and the normalized Cauchy square -/
noncomputable section
namespace ADM.Slice.Signed
open Filter Set Finset
open Endpoint (q halfSq Mean)
open scoped Topology
set_option maxHeartbeats 1000000

namespace Band
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] (p : Band Ω) (m : Mean Ω)
    (pk : Peak m p.a) (hb : ∀ ξ, 0 < p.b ξ)
include pk hb

/-- The signed normal series converges at both endpoints as well as inside. -/
theorem F_sum {t : ℝ} (ht : |t| ≤ 1) :
    HasSum (fun n => p.F m n * t^n) (m.avg (p.root t)) := by
  obtain ⟨ρ,K,hρ,h₁,hK,hd,_⟩ := p.comparison m pk hb
  have hs : Summable (fun n => K * |Endpoint.d 1 ρ n| * t^n) := by
    apply ((Coeff.d_summable hρ h₁ le_rfl).abs.mul_left K).of_norm_bounded
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (mul_nonneg hK.le (abs_nonneg _))]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) ht)
  unfold F
  apply m.evaluate
  apply Endpoint.Band.weighted_sum (R:=p.r) (B:=fun ξ => Endpoint.d (p.a ξ) (p.b ξ))
    (V:=fun ξ => Real.sqrt (q (p.a ξ) (p.b ξ) t)) hs
  · intro ξ n
    exact (hd ξ n).trans <| (mul_le_of_le_one_right
      (mul_nonneg hK.le (abs_nonneg _)) (pow_le_one₀ (pk.pos ξ).le (pk.le ξ))).trans
        (le_abs_self _)
  · exact fun ξ => Coeff.d_boundary (hb ξ) (p.gap ξ) (pk.le ξ) ht
  · intro n ξ
    rw [ContinuousMap.mul_apply,p.D_apply]
  · exact fun _ => rfl

/-- For the inverse cubic row we stay strictly inside the radius. -/
theorem G_sum {t : ℝ} (ht : |t| < 1) (Y : C(Ω,ℝ))
    (he : ∀ ξ, Y ξ = p.r ξ *
      (halfSq (p.a ξ) (p.b ξ) / (Real.sqrt (q (p.a ξ) (p.b ξ) t))^3)) :
    HasSum (fun n => p.G m n * t^n) (m.avg Y) := by
  obtain ⟨ρ,K,hρ,h₁,hK,_,hg⟩ := p.comparison m pk hb
  have hs : Summable (fun n => K * Endpoint.g 1 ρ n * t^n) := by
    simp_rw [mul_assoc]
    exact (Endpoint.g_sum hρ h₁ (show |t| * 1 < 1 by rwa [mul_one])).summable.mul_left K
  unfold G
  apply m.evaluate
  apply Endpoint.Band.weighted_sum (R:=p.r) (B:=fun ξ => Endpoint.g (p.a ξ) (p.b ξ))
    (V:=fun ξ => halfSq (p.a ξ) (p.b ξ) /
      (Real.sqrt (q (p.a ξ) (p.b ξ) t))^3) hs
  · intro ξ n
    rw [abs_of_nonneg (Endpoint.g_nonneg (hb ξ).le (p.gap ξ).le n)]
    exact (hg ξ n).trans <| (mul_le_of_le_one_right
      (mul_nonneg hK.le (Endpoint.g_nonneg hρ.le h₁.le _))
        (pow_le_one₀ (pk.pos ξ).le (pk.le ξ))).trans (le_abs_self _)
  · exact fun ξ => Endpoint.g_sum (hb ξ) (p.gap ξ)
      ((mul_le_of_le_one_right (abs_nonneg t) (pk.le ξ)).trans_lt ht)
  · intro n ξ
    rw [ContinuousMap.mul_apply,p.G_apply]
  · exact he

/-- The coefficient of the signed mean has an absolutely summable majorant
after removing the endpoint moment. -/
theorem F_majorant :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, |p.F m n| ≤ u n * M m p.a n := by
  obtain ⟨ρ,K,hρ,h₁,_,hd,_⟩ := p.comparison m pk hb
  let u (n : ℕ) := ‖p.r‖ * (K * |Endpoint.d 1 ρ n|)
  refine ⟨u,((Coeff.d_summable hρ h₁ le_rfl).abs.mul_left K).mul_left ‖p.r‖,?_⟩
  intro n
  have hp (ξ : Ω) : |(p.r * p.unit.D n) ξ| ≤ (u n • p.a^n) ξ := by
    rw [ContinuousMap.mul_apply,p.D_apply,abs_mul,ContinuousMap.smul_apply,smul_eq_mul,
      ContinuousMap.pow_apply]
    unfold u
    rw [mul_assoc ‖p.r‖]
    exact mul_le_mul (p.r.norm_coe_le_norm ξ) (hd ξ n) (abs_nonneg _) (norm_nonneg _)
  change |m.avg (p.r * p.unit.D n)| ≤ u n * m.avg (p.a^n)
  rw [← smul_eq_mul (u n),← map_smul,abs_le,neg_le]
  exact ⟨by rw [← map_neg]; exact m.mono fun ξ => (neg_le_abs _).trans (hp ξ),
    m.mono fun ξ => (le_abs_self _).trans (hp ξ)⟩

/-- Positive correlation of powers controls the square without losing an
extra factor of degree. -/
theorem square_bound :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, |conv (p.F m) (p.F m) n| ≤ u n * M m p.a n := by
  obtain ⟨u,hu,hd⟩ := p.F_majorant m pk hb
  have hp (k : ℕ) : 0 ≤ u k := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hd k)) (pk.M_pos k)
  refine ⟨conv u u,(hasSum_sum_range_mul_of_summable_norm hu.norm hu.norm).summable,?_⟩
  intro n
  unfold conv
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro k hk
  have h := pk.M_mul k (n-k)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))] at h
  rw [abs_mul]
  calc
    _ ≤ (u k * M m p.a k) * (u (n-k) * M m p.a (n-k)) :=
      mul_le_mul (hd k) (hd (n-k)) (abs_nonneg _) ((abs_nonneg _).trans (hd _))
    _ = (u k * u (n-k)) * (M m p.a k * M m p.a (n-k)) := mul_mul_mul_comm _ _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h (mul_nonneg (hp k) (hp (n-k)))

#print axioms F_sum
#print axioms G_sum
#print axioms F_majorant
#print axioms square_bound

end Band
end ADM.Slice.Signed
