import TorusQuadraticBridgeStrong

/-! Transfer of bounded observations with independent compact targets. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site coefficient)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff)
open TorusAtlas.Clip (Window domain domain_iff)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral analyze law)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site} {l : ℝ}

open AntiWick.Infinite (End)
variable {K : Set ↥neutral} {ε : ℝ}

theorem strong_compact (w : Window u a) (ρ : TorusQuantum.Width) (hK : IsCompact K)
    (he : 0 < ε) : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ t, |t| ≤ a → error β ρ w x h t < ε := by
  obtain ⟨R,_,hR,hcov⟩ := hK.finite_cover_balls (show 0 < ε/4 by positivity)
  have hf := (eventually_all_finite hR).mpr (fun x _ => all_strong w ρ x (half_pos he))
  filter_upwards [hf] with h hh β hm x hx t ht
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov hx)
  have hd := Metric.mem_ball.mp hxy
  rw [dist_eq_norm] at hd
  exact (error_transfer β ρ w x y h t).trans_lt (by linarith only [hd,hh y hy β hm t ht])

/-- Compare a Heisenberg reading against a target drawn from the same
compact set as the input. No comparison on arbitrary moving inverse inputs
is required. -/
theorem transfer (w : Window u a) (ρ : TorusQuantum.Width) (hK : IsCompact K)
    (he : 0 < ε) : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ y ∈ K, ∀ t r, |t| ≤ a → |r| ≤ a → ∀ B : End, ‖B‖ ≤ 1 →
      let U := clockU (atPlanck β h) ρ w
      let V := evolution (atPlanck β h) ρ w
      ‖(U r).symm (B (U t x)) - y‖ < ‖(V r).symm (B (V t x)) - y‖ + ε := by
  filter_upwards [strong_compact w ρ hK (half_pos he)] with h hh β hm x hx y hy t r ht hr B hB
  intro U V
  have hq := (dist_triangle (B (U t x)) (B (V t x)) (U r y)).trans
    (add_le_add le_rfl (dist_triangle (B (V t x)) (V r y) (U r y)))
  rw [dist_comm (V r y)] at hq
  simp only [dist_eq_norm] at hq
  have hx' : ‖B (U t x) - B (V t x)‖ < ε/2 := by
    rw [← map_sub]
    exact ((B.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hB)).trans_lt
      (hh β hm x hx t ht)
  have hy' : ‖U r y - V r y‖ < ε/2 := hh β hm y hy r hr
  rw [← (U r).norm_map ((U r).symm (B (U t x)) - y),map_sub,(U r).apply_symm_apply,
    ← (V r).norm_map ((V r).symm (B (V t x)) - y),map_sub,(V r).apply_symm_apply]
  linarith only [hq,hx',hy']

#print axioms strong_compact
#print axioms transfer
end ADM.Quantum.Osgood.Quadratic
