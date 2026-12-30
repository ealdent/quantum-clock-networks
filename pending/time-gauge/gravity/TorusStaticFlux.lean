import TorusStaticResponse

/-! # The exact linearized vector constraint at a constant background -/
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

open EinsteinVertex (jet_sum)

theorem flux_jet {P q : ℝ → Tensor R} {B A : Tensor R}
    (hp : MatJet P B) (hq : MatJet q A) (h0 : P 0 = 0) (a : I) :
    JetVariation (fun t => flux (q t) (P t) a) (flux (q 0) B a) := by
  unfold flux
  refine jet_sum fun i => jet_sum fun j => ?_
  have h1 := (hp i j).mul ((hq i j).d a)
  have h2 := ((hp i j).mul (hq a j)).d i
  have h3 := ((hp i j).mul (hq i a)).d j
  simpa only [h0,Pi.zero_apply,zero_mul,add_zero] using h1.sub (h2.add h3)

theorem vanish_from_center {F : ℝ → R} {f : R} (h : JetVariation F f)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), LatticeExact.center (F t) = 0)
    (hm : avg f = 0) : f = 0 := by
  apply eval_ext
  intro y
  have e : (fun t => eval y (F t)) =ᶠ[𝓝 0] fun t => avg (F t) := by
    filter_upwards [he] with t ht
    have ht' := sub_eq_zero.mp ht
    exact (congrArg (eval y) ht').trans (by rw [map_smul,map_one,smul_eq_mul,mul_one])
  rw [map_zero,← hm]
  exact (h.base.pointwise y).unique (h.base.average.congr_of_eventuallyEq e)

theorem flux_zero (hd : Ball s u.t (staticState r e)) (x p : Coord) (j : I) :
    flux (g (center u e r)).q (response u r e x p) j = 0 := by
  have hj := flux_jet (response_jet hd x p) (metric_jet hd x p) (initial hd x p) j
  rw [shape_zero] at hj
  refine vanish_from_center hj ?_ ?_
  · filter_upwards [TorusAtlas.line_inside u hd x p] with t ht
    exact (smul_eq_zero.mp (u.vector ht j)).resolve_left (by norm_num)
  rw [flux_mean]
  have hg : dT chart j (g (center u e r)).q = 0 := funext fun i => funext fun k =>
    constant hd i k j
  rw [hg,pair_zero,map_zero]

#print axioms flux_jet
#print axioms vanish_from_center
#print axioms flux_zero

end ADM.Quantum.Osgood.Static
