import TorusStaticBounds
import TorusNoether

/-! # Einstein spacetime for all constant shape moduli in the clipping window -/
noncomputable section
namespace ADM.Quantum.Osgood.Static
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler LatticeLift LatticeReduced
open LatticeChart (Complement Mcost scalarEq vectorEq shifted)
open LatticeAtlas (Free)
open TorusModuli (Hom uniform)
open TorusAtlas (Atlas Ball Coord frame frame_free line)
open TorusAtlas.Clip (Window domain domain_iff)
open EinsteinKinetic (MatJet)
open Real (exp)
variable {s c a r : ℝ} {u : Atlas s c} {e : Hom} {x p : Coord}

open TorusAtlas TorusMetric
open TorusAtlas.Homogeneous (Rate Tangent)

def history (s : ℝ) (e : Hom) (t : ℝ) := staticState (s+t) e

theorem smooth (s : ℝ) (e : Hom) : ContDiff ℝ ∞ (history s e) := by
  unfold history staticState
  fun_prop

theorem tangent (s : ℝ) (e : Hom) (t : ℝ) : HasDerivAt (history s e) (1,0,0) t :=
  ((hasDerivAt_id' t).const_add s).prodMk
    ((hasDerivAt_const t ((e,0):Coord)).prodMk (hasDerivAt_const t (0:Coord)))

theorem vacuum (hd : Ball s u.t (staticState r e)) :
    LatticeExact.Vacuum c (u.z (staticState r e)) (u.W (staticState r e)) :=
  u.diagonal (r:=r) (a:=e) (b:=0) (x:=0) hd

theorem rate (hd : Ball s u.t (staticState r e)) : Rate u (staticState r e) (1,0,0) := by
  refine ⟨rfl,?_,?_⟩
  · change Project.Matches _ (frame 0)
    simp [Project.Matches,Atlas.velocity,stationary hd,pair_zero]
  · change Project.Matches _ (frame 0)
    simp [Project.Matches,Atlas.force,stationary hd,pair_zero]

theorem solution (w : Window u a) (ha : ‖e‖ ≤ a) :
    Noether.HamiltonOn u (history s e) (Ioo (-a) a) := by
  intro t ht
  have h : |s+t-s| ≤ a := by rw [add_sub_cancel_left]; exact (abs_lt.mpr ht).le
  have hd := inside w ha h
  exact ⟨hd,_,tangent s e t,rate hd⟩

theorem einstein (w : Window u a) (ha : ‖e‖ ≤ a) (b : Gauge u)
    {t : ℝ} (ht : |t| < a) (y : Point) (v l : Tangent) :
    Spacetime.Geometry.ricci b (history s e) t y v l =
      3*c^2/16 * Homogeneous.line b (history s e t) y v l := by
  have h := solution w ha
  have ht' := abs_lt.mp ht
  exact h.of_charge b isOpen_Ioo isPreconnected_Ioo (smooth s e).contDiffOn
    (show t ∈ Ioo (-a) a from ht') ((u.vacuum_iff (h t ht').1).mp (vacuum (h t ht').1)) ht' y v l

#print axioms smooth
#print axioms tangent
#print axioms vacuum
#print axioms rate
#print axioms solution
#print axioms einstein

end ADM.Quantum.Osgood.Static
