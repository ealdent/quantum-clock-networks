import TorusGravitonEdgeTransport
import TorusGravitonEdgeBudget

/-! # One finite launch state transports all its measured phases -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End)
open Sample (Hilbert)
open Real (exp)
variable {s c a x t k q p h D C ε η : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {N L : ℕ} {i : Site} {y : Hilbert}
  {z : ℂ} {ψ : ℝ → Hilbert}

def accuracyCost (s c a C : ℝ) := transportCost s c a * (2 + 4*C*exp 8)

theorem phase_loss_bound
    (hc : c ≠ 0) (hi : siteFreq i ≤ 4) (hqp : q ≠ 0 ∨ p ≠ 0)
    (hx : |x| ≤ a) (ht : |t| ≤ a) (hy : ∀ r, |r| ≤ a → ‖ψ r‖ = 1)
    (hh : 0 < h) (hb : Affordable h N) (hC : 0 ≤ C)
    (hd : Controlled s c a (C*((N:ℝ)+1)) h ψ)
    (h₀ : loss (ray q p) (moment (depth N) 1 (unitEntry i (ψ x).val)) ≤
      (N:ℝ) / depth N + 1 / ((N:ℝ)+1)) :
    phaseLoss i (depth N) (gain s c i) x q p ψ t ≤ accuracyCost s c a C / ((N:ℝ)+1) := by
  have hL : 0 < depth N := Nat.zero_lt_of_lt (depth_gt N)
  have he : 0 ≤ perEntry C h N := by unfold perEntry; positivity
  have ht' := phase_transport hL hc hi s hqp hx ht hy he
  have hg : exp (2 * siteFreq i) ≤ exp 8 := Real.exp_le_exp.mpr (by linarith only [hi])
  have hL' : phaseLoss i (depth N) (gain s c i) x q p ψ x ≤
      (N:ℝ) / depth N + 1 / ((N:ℝ)+1) := by
    rwa [phaseLoss,phase_self]
  have hbd := add_le_add (add_le_add hL' (le_refl (1/(depth N:ℝ)))) (table_cost hC hh hb)
  rw [initial_cost] at hbd
  refine (ht' ?_).trans ((mul_le_mul_of_nonneg_left hbd (transport_pos s c a).le).trans_eq ?_)
  · intro r hr j hj
    obtain ⟨z,hz,hr'⟩ := hd i (depth N+1) j (j+1) (by omega) (by omega) r hr
    refine ⟨z,hz,hr'.trans ?_⟩
    rw [Nat.cast_add_one,perEntry]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg (by positivity)) (by positivity)) (by positivity)
  · rw [← add_div,mul_div_assoc',accuracyCost]

theorem prepared_phase (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C > (0:ℝ), ∀ β : ScaleTT.Frame, Matched s β → ∀ h : ℝ,
      0 < h → h ≤ ((allowance s)⁻¹)^2 →
      ∀ {S : Finset Site} {α : Site → ℂ} {N : ℕ} {y : Hilbert}, Affordable h N →
      Prepared S α N y → ∀ i ∈ S, siteFreq i ≤ 4 → ∀ q p, q ≠ 0 ∨ p ≠ 0 →
        α i = ray q p → ∀ x t, |x| ≤ a → |t| ≤ a →
          phaseLoss i (depth N) (gain s c i) x q p (travel β ρ w h x y) t ≤ C / ((N:ℝ)+1) := by
  obtain ⟨C,hC,hc⟩ := travel_control w ρ
  refine ⟨accuracyCost s c a C,mul_pos (transport_pos _ _ _) (by positivity),?_⟩
  intro β hm h hh hs S α N y hb hy i hi hi' q p hqp hp x t hx ht
  refine phase_loss_bound u.branch hi' hqp hx ht
    (fun r _ => travel_unit β ρ w h x r hy.unit) hh hb hC (hc β hm h hh hs hy x hx) ?_
  rw [travel_self,← hp]
  exact (hy.moments hi (depth_gt N)).2

#print axioms phase_loss_bound
#print axioms prepared_phase

end ADM.Quantum.Osgood.Pair.Edge
