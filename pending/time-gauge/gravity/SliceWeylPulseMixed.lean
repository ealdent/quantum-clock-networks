import SliceWeylPulseGrowth

/-! # Absolute convergence for two ordered unbounded fields -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Pulse
open Filter Set
open Bounded
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000
variable {n N : ℕ} {a b : Mode → ℂ} {x : Core}

theorem coefficient_diagonal (r s : ℝ) (k : ℕ) :
    ∑ p ∈ Finset.antidiagonal k, (r^p.1 / (p.1.factorial:ℝ)) * (s^p.2 / (p.2.factorial:ℝ)) =
      (r+s)^k / (k.factorial:ℝ) := by
  rw [(Commute.all r s).add_pow',Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [nsmul_eq_mul,← Finset.mem_antidiagonal.mp hp,Nat.cast_add_choose]
  field_simp

theorem mixed_growth_sum (A : ℝ) (n : ℕ) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Summable (fun p : ℕ × ℕ => (r^p.1 / (p.1.factorial:ℝ)) *
      (s^p.2 / (p.2.factorial:ℝ)) * growth A n (p.1+p.2)) := by
  let f := fun p : ℕ × ℕ => (r^p.1 / (p.1.factorial:ℝ)) *
    (s^p.2 / (p.2.factorial:ℝ)) * growth A n (p.1+p.2)
  have hf (p : ℕ × ℕ) : 0 ≤ f p := mul_nonneg (by positivity) (growth_nonneg _ _ _)
  change Summable f
  rw [← Finset.sigmaAntidiagonalEquivProd.summable_iff]
  refine (summable_sigma_of_nonneg (fun _ => hf _)).mpr
    ⟨fun _ => (hasSum_fintype _).summable,(growth_sum A n (r+s) (add_nonneg hr hs)).congr ?_⟩
  intro k
  change (r+s)^k / (k.factorial:ℝ) * growth A n k = ∑' p : Finset.antidiagonal k, f p.val
  rw [tsum_fintype,← coefficient_diagonal,Finset.sum_mul,← Finset.sum_finset_coe]
  change _ = ∑ p : (↑(Finset.antidiagonal k) : Set (ℕ × ℕ)), f p.val
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold f
  rw [Finset.mem_antidiagonal.mp p.property]

variable (ha : Summable (fun k => ‖a k‖^2)) (h0 : ∀ i, a (0,i) = 0)
variable (hb : Summable (fun k => ‖b k‖^2)) (hb0 : ∀ i, b (0,i) = 0)

theorem mixed_norm (hx : Below n x) (k l : ℕ) :
    ‖embed ((radiation a ha h0 ^ k * radiation b hb hb0 ^ l) x)‖ ≤
      growth (max (mass a) (mass b)) n (k+l) * ‖embed x‖ := by
  rw [Module.End.mul_apply,Nat.add_comm k l,growth_add,mul_assoc]
  refine (power_norm ha h0 (power_below hb hb0 hx l) k).trans
    (mul_le_mul (growth_mono (le_max_left _ _) _ _) ?_ (norm_nonneg _) (growth_nonneg _ _ _))
  exact (power_norm hb hb0 hx l).trans
    (mul_le_mul_of_nonneg_right (growth_mono (le_max_right _ _) _ _) (norm_nonneg _))

/-- No commutation or frequency support hypothesis is used. -/
theorem mixed_entire (z w : ℂ) (x : Core) :
    Summable (fun p : ℕ × ℕ => ‖(coefficient z p.1 * coefficient w p.2) •
      embed ((radiation a ha h0 ^ p.1 * radiation b hb hb0 ^ p.2) x)‖) := by
  obtain ⟨n,hx⟩ := has_cap x
  have hs := mixed_growth_sum (max (mass a) (mass b)) n ‖z‖ ‖w‖ (norm_nonneg _) (norm_nonneg _)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
    (hs.mul_right ‖embed x‖)
  rw [norm_smul,norm_mul,coefficient_norm,coefficient_norm,
    mul_assoc (_ * _) (growth _ _ _)]
  exact mul_le_mul_of_nonneg_left (mixed_norm ha h0 hb hb0 hx _ _) (by positivity)

#print axioms mixed_growth_sum
#print axioms mixed_entire

end ADM.Slice.Tidal.Fock.Pulse
