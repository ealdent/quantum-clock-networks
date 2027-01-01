import TorusQuantumClock
import BargmannProjective

/-! # Every exhaustion has unbounded vacuum speed in projective space -/
noncomputable section
namespace ADM.Quantum.TorusQuantum
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open ScaleQuantum Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 970000

variable {S T : Finset Site} {s c r : ℝ}
variable (b : ScaleTT.Frame) (ρ : Width) (hc : c ≠ 0)

open ScaleTT (waveSites)
variable {n N : ℕ}

theorem speed_bound (hn : 0 < n) (hS : waveSites n hn ⊆ S) (hN : 3 ≤ N)
    (r : ℝ) (z : ℂ) :
    speedRate c r b.unit * (n:ℝ) ≤
      ‖(model b ρ hc S).velocity N r + z • ket ((model b ρ hc S).vacuum N)‖^2 := by
  obtain ⟨_,_,_,p,_,hp,_,he,_⟩ := clock b ρ hc hn hS hN r
  exact he.trans ((model b ρ hc S).shifted_response_le p hp r z)

include hc in
theorem speed_large (r : ℝ) {d : ℝ} (hd : 0 < d) (B : ℝ) :
    ∃ n : ℕ, 0 < n ∧ B < speedRate c r d * (n:ℝ) := by
  have he := speedRate_pos hc r hd
  obtain ⟨m,hm⟩ := exists_nat_gt (B / speedRate c r d)
  exact ⟨m+1,Nat.succ_pos _,(div_lt_iff₀' he).mp (hm.trans (by exact_mod_cast Nat.lt_succ_self m))⟩

/-- Exhaustion can be any filter. Monotone cutoffs, convergence of
widths, and a coherent phase convention are all unnecessary. -/
theorem divergent_speed {α : Type*} {l : Filter α} (r : ℝ)
    (S : α → Finset Site) (hS : Tendsto S l atTop)
    (N : α → ℕ) (hN : ∀ᶠ j in l, 3 ≤ N j)
    (B : α → ScaleTT.Frame) {d : ℝ} (hd : 0 < d) (hb : ∀ j, (B j).unit = d)
    (R : α → Width) (z : α → ℂ) :
    Tendsto (fun j => ‖(model (B j) (R j) hc (S j)).velocity (N j) r +
      z j • ket ((model (B j) (R j) hc (S j)).vacuum (N j))‖^2) l atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨n,hn,hm⟩ := speed_large hc r hd b
  filter_upwards [hS.eventually (eventually_ge_atTop (waveSites n hn)),hN] with j hj hj'
  have h := speed_bound (B j) (R j) hc hn (show waveSites n hn ⊆ S j from hj) hj' r (z j)
  rw [hb] at h
  exact hm.le.trans h

#print axioms speed_bound
#print axioms divergent_speed

end ADM.Quantum.TorusQuantum
