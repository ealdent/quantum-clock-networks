import GowdyOrbitReadGap

/-! # Separating continuous periodic profiles with a finite detector -/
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

def Equivalent (u v : ℝ → ℝ) := ∃ δ c : ℝ, ∀ x, v x = u (x+δ) + c

theorem related_iff (hs : 0 < s) (hu : Continuous u) (pu : Function.Periodic u (2*Real.pi))
    (hv : Continuous v) (pv : Function.Periodic v (2*Real.pi)) :
    Related (pCos s v) (pSin s v) (pCos s u) (pSin s u) ↔ Equivalent u v := by
  constructor
  · rintro ⟨θ,hθ⟩
    apply (OrbitFourier.orbit_iff hu pu hv pv).mp
    refine ⟨θ,fun i => ?_⟩
    have hi := hθ {i} i (mem_singleton_self i)
    have hn := (Real.sqrt_pos.mpr (mul_pos hs (freq_pos i))).ne'
    simp only [pCos,pSin,←mul_div_assoc,←add_div,div_left_inj' hn] at hi
    exact hi
  rintro ⟨θ,c,h⟩
  exact ⟨θ,fun S => OrbitGauge.matches_shift hu pu h S s⟩

theorem profile_gap (hs : 0 < s) (hu : Continuous u) (pu : Function.Periodic u (2*Real.pi))
    (hv : Continuous v) (pv : Function.Periodic v (2*Real.pi)) (h : ¬ Equivalent u v) :
    ∃ S : Finset ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ T : Finset ℕ, S ⊆ T →
      ∀ θ : ℝ, ε ≤ distanceSq T (pCos s v) (pSin s v) (pCos s u) (pSin s u) θ :=
  finite_gap (mt (related_iff hs hu pu hv pv).mp h)

#print axioms related_iff
#print axioms profile_gap

end ADM.Gowdy.OrbitRead
