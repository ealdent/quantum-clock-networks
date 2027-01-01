import GowdyOrbitClockRetain

/-! # A single area ratio reading with or without auxiliary coherent signals -/
noncomputable section
namespace ADM.Gowdy.OrbitClock
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Single Physical OrbitMeter
open OrbitPack (budget reserve reserve_pos)
open Set
open scoped InnerProductSpace
variable {K : Set Single.Point} {X Y : ℕ → ℝ} {r B C δ : ℝ}

open Weyl (Time)
open ArealLabel OrbitRead
open scoped ContDiff
variable {s : Time} {u : ℝ → ℝ}

theorem occupied (d : Design K) (hK : IsCompact K) (hu : ContDiff ℝ 1 u)
    (pu : Function.Periodic u (2*Real.pi))
    (hρ : ∀ i ∈ d.sites, 0 < radius (pCos s.val u) (pSin s.val u) i) :
    ∃ w : ℝ, 1 ≤ w ∧ Reports K (fun A => full s.val u (power w A))
      (fun A => reader d hK (pCos s.val u) (pSin s.val u) w A) ratio := by
  obtain ⟨_,_,hb⟩ := bounded s.property hu pu
  exact unmodified d hK hb hρ

theorem arbitrary (d : Design K) (hK : IsCompact K) (s : Time) (hu : ContDiff ℝ 1 u)
    (pu : Function.Periodic u (2*Real.pi)) :
    let X := pCos s.val u
    let Y := pSin s.val u
    ∃ b : ℝ, 1 ≤ b ∧
      Reports K (augmented d.sites X Y b)
        (fun A => reader d hK (addX d.sites X Y b A) (addY d.sites X Y b A) (width b A) A) ratio ∧
      ∀ T : ℝ → Finset ℕ, Tendsto (fun A => budget (T A) (addX d.sites X Y b A - X)
        (addY d.sites X Y b A - Y)) atTop (𝓝 0) := by
  obtain ⟨_,_,hb⟩ := bounded s.property hu pu
  obtain ⟨b,hb',h⟩ := supplemented d hK hb
  exact ⟨b,hb',h,cost hb' _ _ _⟩

#print axioms occupied
#print axioms arbitrary

end ADM.Gowdy.OrbitClock
