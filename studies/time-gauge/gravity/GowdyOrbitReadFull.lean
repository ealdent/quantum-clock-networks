import GowdyOrbitReadPacket
import GowdyOrbitLimitWeight

/-! # No mode cutoff is required to resolve distinct profiles -/
noncomputable section
namespace ADM.Gowdy.OrbitRead
open Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Gowdy.UV Gowdy.ArealLabel Gowdy.OrbitPack
open Real (cos sin)
open scoped ContDiff InnerProductSpace
variable {X Y X' Y' : ℕ → ℝ} {u v : ℝ → ℝ} {s : ℝ}

open OrbitGauge (Matches)
variable {S T : Finset ℕ}

open Physical

def full (s : ℝ) (u : ℝ → ℝ) (r : ℝ) :=
  OrbitLimit.prepared (pCos s u) (pSin s u) r

theorem full_unit (s : ℝ) (u : ℝ → ℝ) (r : ℝ) : ‖full s u r‖ = 1 :=
  OrbitLimit.prepared_unit _ _ _

theorem full_limit (hs : 0 < s) (hu : ContDiff ℝ 1 u) (pu : Function.Periodic u (2*Real.pi))
    (r : ℝ) : Tendsto (fun n => packet (range n) s u r) atTop (𝓝 (full s u r)) := by
  obtain ⟨_,_,h⟩ := bounded hs hu pu
  exact OrbitLimit.prepared_tendsto (OrbitLimit.summable_of_budget h) _

theorem full_eq (hs : 0 < s) (hu : ContDiff ℝ 1 u) (pu : Function.Periodic u (2*Real.pi))
    (hv : ContDiff ℝ 1 v) (pv : Function.Periodic v (2*Real.pi))
    (he : Equivalent u v) (r : ℝ) : full s u r = full s v r := by
  refine tendsto_nhds_unique (full_limit hs hu pu r) ?_
  simpa only [←packet_eq hu.continuous pu he] using full_limit hs hv pv r

theorem full_gap (hs : 0 < s) (hu : ContDiff ℝ 1 u) (pu : Function.Periodic u (2*Real.pi))
    (hv : ContDiff ℝ 1 v) (pv : Function.Periodic v (2*Real.pi)) (he : ¬ Equivalent u v) :
    ∃ C ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 1 ≤ r → ‖⟪full s v r,full s u r⟫_ℂ‖^2 ≤
        (Real.exp (-r^2 * ε / 4) * (r / reserve C))^2 := by
  obtain ⟨U,_,hU⟩ := bounded hs hu pu
  obtain ⟨V,_,hV⟩ := bounded hs hv pv
  obtain ⟨ε,hε,hgap⟩ := tail_gap (mt (related_iff hs hu.continuous pu hv.continuous pv).mp he)
  exact ⟨max U V, ε,hε,fun _ hr => OrbitLimit.overlap_le hr
    (fun T => (hV T).trans (le_max_right _ _)) (fun T => (hU T).trans (le_max_left _ _)) hgap⟩

theorem full_separated (hs : 0 < s) (hu : ContDiff ℝ 1 u) (pu : Function.Periodic u (2*Real.pi))
    (hv : ContDiff ℝ 1 v) (pv : Function.Periodic v (2*Real.pi)) (he : ¬ Equivalent u v) :
    Tendsto (fun r => ‖⟪full s v r,full s u r⟫_ℂ‖^2) atTop (𝓝 0) := by
  obtain ⟨C,ε,hε,h⟩ := full_gap hs hu pu hv pv he
  exact squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _)
    ((eventually_ge_atTop 1).mono fun i hi => h i hi) (envelope_zero C hε)

#print axioms full_unit
#print axioms full_limit
#print axioms full_eq
#print axioms full_gap
#print axioms full_separated

end ADM.Gowdy.OrbitRead
