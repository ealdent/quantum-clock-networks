import GowdyOrbitReadProfile

/-! # Finite coherent packets resolve the orbit of a smooth profile -/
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
def packet (S : Finset ℕ) (s : ℝ) (u : ℝ → ℝ) (r : ℝ) : fixed :=
  prepared S (pCos s u) (pSin s u) r

theorem packet_unit (S : Finset ℕ) (s : ℝ) (u : ℝ → ℝ) (r : ℝ) :
    ‖packet S s u r‖ = 1 := prepared_unit _ _ _ _

theorem packet_eq (hu : Continuous u) (pu : Function.Periodic u (2*Real.pi))
    (he : Equivalent u v) (S : Finset ℕ) (s r : ℝ) :
    packet S s u r = packet S s v r := by
  obtain ⟨_,_,h⟩ := he
  exact OrbitGauge.prepared_invariant hu pu h S r s

theorem packet_gap (hs : 0 < s) (hu : ContDiff ℝ 1 u) (pu : Function.Periodic u (2*Real.pi))
    (hv : ContDiff ℝ 1 v) (pv : Function.Periodic v (2*Real.pi)) (he : ¬ Equivalent u v) :
    ∃ S : Finset ℕ, ∃ C ε : ℝ, 0 < ε ∧
      ∀ T : Finset ℕ, S ⊆ T → ∀ r : ℝ, 1 ≤ r →
        ‖⟪packet T s v r,packet T s u r⟫_ℂ‖^2 ≤
          (Real.exp (-r^2 * ε / 4) * (r / reserve C))^2 := by
  obtain ⟨U,_,hU⟩ := bounded hs hu pu
  obtain ⟨V,_,hV⟩ := bounded hs hv pv
  obtain ⟨S,ε,hε,hgap⟩ := profile_gap hs hu.continuous pu hv.continuous pv he
  exact ⟨S,max U V, ε,hε,fun T hT _ hr => overlap_le hr
    ((hV T).trans (le_max_right _ _)) ((hU T).trans (le_max_left _ _)) (hgap T hT)⟩

#print axioms packet_unit
#print axioms packet_eq
#print axioms packet_gap

end ADM.Gowdy.OrbitRead
