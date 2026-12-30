import TorusGravitonPrice
import TorusGravitonWave
import TorusGravitonODE
import TorusGravitonShift

/-! # Local fluctuation law for any traveling pair of the interacting vacuum -/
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

theorem gain_ne (hc : c ≠ 0) (s : ℝ) (i : Site) : gain s c i ≠ 0 := by
  have hi : 0 < siteFreq i := TensorForm.K_pos _
  unfold gain
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (by norm_num) hc) (Real.exp_pos _).ne') hi.ne'

theorem approx (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β) (i : Site) :
    Approx (gain s c i) a (vacuumEntries i (atPlanck β) ρ w) := by
  obtain ⟨C,hC,h⟩ := expansion_all w ρ i
  refine vacuumEntries_approx (C:=fun r t => cost C (atPlanck β r) ρ w i t) ?_
    (small_cost w ρ hm i hC)
  filter_upwards [(atPlanck_limit β).eventually (gt_mem_nhds zero_lt_one)] with r hr t ht
  let b := atPlanck β r
  have hu : b.unit ≤ 1 := le_of_sq_le_sq (by rw [one_pow]; exact hr.le) zero_le_one
  refine ⟨cost_pos hC,fun z y => ?_,fun z y => ?_,fun z => ?_⟩
  · simp only [cost,Noise.times,normalized,spectator_left]
  · simp only [cost,Noise.times,normalized,spectator_right]
  · refine (h b (at_matched hm r) t ht z).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (mul_le_mul_of_nonneg_left (young b.positive hu (spectator_nonnegative b ρ w i t z))
      hC).trans_eq (mul_assoc _ _ _).symm

def state (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h t : ℝ) : ↥neutral :=
  clockU (atPlanck β h) ρ w t vacuum

theorem unit (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h t : ℝ) :
    ‖state β ρ w h t‖ = 1 := by
  rw [state,LinearIsometryEquiv.norm_map,AntiWick.Infinite.vacuum_unit]

theorem local_limit (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (i : Site) (n m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ a →
      ‖unitEntry i (state β ρ w h t).val n m - solution (v (gain s c i)) n m t‖ < ε :=
  (approx w ρ hm i).uniform (v_squeeze (gain_ne u.branch s i)) n m ε hε

theorem down_limit (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (i : Site) (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ a →
      ‖down i N (state β ρ w h t) - v (gain s c i) t • state β ρ w h t‖ ^ 2 ≤
        ‖v (gain s c i) t‖ ^ (2*N+2) + 3*N*ε := by
  have H := eventually_all.mpr fun n : Fin (N+1) => eventually_all.mpr fun m : Fin (N+1) =>
    local_limit w ρ hm i n m ε hε
  filter_upwards [H] with h hh t ht
  refine down_residual (unit _ _ _ _ _) ((v_squeeze (gain_ne u.branch s i)).inside t).le ?_
  intro n m hn hm'
  exact (hh ⟨n,Nat.lt_succ_of_le hn⟩ ⟨m,Nat.lt_succ_of_le hm'⟩ t ht).le

#print axioms gain_ne
#print axioms approx
#print axioms unit
#print axioms local_limit
#print axioms down_limit

end ADM.Quantum.Osgood.Pair
