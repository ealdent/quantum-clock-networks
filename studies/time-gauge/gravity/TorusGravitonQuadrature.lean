import TorusGravitonVariance

/-! # Correlation-robust second moment on the neutral sector -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed law vacuum)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Coord cutoff weaken)
open TorusAtlas.Clip (Window data data_mem domain compactSet mem_compactSet cutoff_mem rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
variable {s c a r t J m : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}
open Fluct (Family)
open AntiWick.Infinite (Space)
variable {k T : ℝ} {i : Site} {R : Family}

open AntiWick.Infinite (End)
open Sample (ev ev_eq ev_real Hilbert)
variable {N : ℕ} {x : Hilbert} {y ε : ℝ}

variable {B : Site → End} {z : ℂ} {D : End}

theorem quadrature_cost (D : End) (x : Hilbert) (z : ℂ) :
    ‖quadrature D x - (z.re:ℂ) • x‖ ^ 2 ≤
      ‖D x - z • x‖ ^ 2 + ev x (D * D.adjoint - D.adjoint * D) / 2 := by
  have hr : (z.re:ℂ) = ((1/2:ℝ):ℂ) * (z + conj z) := by
    rw [Complex.add_conj]
    push_cast
    ring
  have he : quadrature D x - (z.re:ℂ) • x =
      ((1/2:ℝ):ℂ) • ((D x - z • x) + (D.adjoint x - conj z • x)) := by
    rw [quadrature,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,hr,mul_smul,
      add_smul,← smul_sub]
    congr 1
    abel
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2),
    ← diff_sq D x z]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 1/2)) 2).trans ?_
  nlinarith only [sq_nonneg (‖D x - z • x‖ - ‖D.adjoint x - conj z • x‖)]

theorem average_cost (hS : S.Nonempty) (hx : ‖x‖ = 1) {f : Site → ℂ}
    (hb : ∀ i ∈ S, ‖B i‖ ≤ 1)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Commute (B i) (B j).adjoint)
    (hr : ∀ i ∈ S, ‖B i x - f i • x‖ ≤ ε) :
    ‖quadrature (collective S B) x - ((mean S f).re:ℂ) • x‖ ^ 2 ≤
      ε^2 + (S.card:ℝ)⁻¹ / 2 :=
  (quadrature_cost _ _ _).trans (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (collective_error hS hr) _)
    (div_le_div_of_nonneg_right (comm_cost hS hx hb hc) (by norm_num)))

theorem mean_const (hS : S.Nonempty) (z : ℂ) : mean S (fun _ => z) = z := by
  have hp : (S.card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hS).ne'
  rw [mean,Finset.sum_const,nsmul_eq_mul,Complex.ofReal_inv,Complex.ofReal_natCast,
    ← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hp : (S.card:ℂ) ≠ 0),one_mul]

#print axioms quadrature_cost
#print axioms average_cost
#print axioms mean_const

end ADM.Quantum.Osgood.Pair
