import GowdyOrbitClock

/-! # Lift the finite detector to the averaged space and recover its error probability -/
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
open History (atArea Space gowdy Kin)
open OrbitRead (history value)
variable {A : Type} [Fintype A]

def atReading (T : Time) (M : Instrument A fixed) (F : Finset A) : Space →L[ℂ] Space :=
  gowdy.observable (Real.log T.val) (∑ a ∈ F, M.effect a)

theorem commutes (T : Time) (M : Instrument A fixed) (F : Finset A) (a : ℝ) (x : Kin fixed) :
    let B := gowdy.lifted (Real.log T.val) (∑ i ∈ F, M.effect i)
    B (gowdy.W a x) = gowdy.W a (B x) :=
  gowdy.lifted_commutes _ _ _ _

theorem descends (T : Time) (M : Instrument A fixed) (F : Finset A) (x : History.tests fixed) :
    atReading T M F (gowdy.classOf x) =
      gowdy.classOf (gowdy.applyTest (Real.log T.val) (∑ a ∈ F, M.effect a) x) :=
  gowdy.observable_descends _ _ x

theorem read_effect (T : Time) (M : Instrument A fixed) (F : Finset A) (z : Space) :
    atArea T (atReading T M F z) = (∑ a ∈ F, M.effect a) (atArea T z) :=
  gowdy.read_observable _ _ _

theorem born (s T : Time) (M : Instrument A fixed) (F : Finset A) (x : fixed) :
    ⟪history s x,atReading T M F (history s x)⟫_ℂ = (M.mass (evolve s T x) F : ℂ) := by
  rw [←(atArea T).inner_map_map (history s x) _,read_effect,value,M.effect_mass]

theorem total (T : Time) (M : Instrument A fixed) : atReading T M Finset.univ = 1 := by
  apply ContinuousLinearMap.ext
  intro z
  apply (atArea T).injective
  rw [read_effect,M.effect_sum]
  rfl

open scoped Classical

def errors (M : Reader) (z : Single.Point) (δ : ℝ) :=
  Finset.univ.filter (fun j => δ ≤ dist (ratio z) (ratio (restore (M.table j))))

theorem history_risk (M : Reader) (z : Single.Point) (x : fixed) (δ : ℝ) :
    ⟪history z.1 x,atReading z.2 M.device (errors M z δ) (history z.1 x)⟫_ℂ =
      (M.reportRisk x ratio z δ : ℂ) :=
  born _ _ _ _ _

#print axioms commutes
#print axioms descends
#print axioms read_effect
#print axioms born
#print axioms total
#print axioms history_risk

end ADM.Gowdy.OrbitClock
