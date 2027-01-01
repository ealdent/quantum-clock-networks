import TorusStaticDivergence
import TorusStaticScalar
import TorusComplementStability

/-! # Uniform control of the complementary momentum on constant tori -/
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

open TorusAtlas.Complementary (errorRate mid stability residualNormSq potential weak_poisson norm_zero)
open TorusLapse (JX)

theorem residual_zero (S : R) : residualNormSq S 0 = avg (S^2) := by
  have he := weak_poisson (potential 0) 0 (by simp)
  simp [dot] at he
  rw [residualNormSq,he,mul_zero,add_zero]

theorem divergence_difference (P Q : Tensor R) (hp : divT chart P = 0) (hq : divT chart Q = 0) :
    divT chart (P-Q) = 0 := by
  funext i
  change divT chart (P-Q) i = 0
  simp only [divT,Pi.sub_apply,map_sub,Finset.sum_sub_distrib]
  change divT chart P i - divT chart Q i = 0
  rw [hp,hq]; simp

variable (hd : Ball s u.t (staticState r e))
include hd

theorem control (B : Tensor R) (hc : Complement B) (hb : divT chart B = 0) :
    avg (pair B B) ≤ 4 * avg ((pair (g (center u e r)).q B)^2) := by
  let d := staticState r e
  have hs := stability (a:=0) (P:=B) (P':=0) (u.metric d) (u.freeX d)
    (by norm_num : (0:ℝ) ≤ 1/1000) (by norm_num) (u.cap d)
    (by simpa only [errorRate,zero_smul,sub_zero] using u.cap d) (by simpa using hc)
  rw [show u.core d = center u e r from rfl] at hs
  have hv : vectorEq (center u e r) B = 0 := by
    funext i
    rw [vectorEq,constant_flux (g _).sq hc.sym (constant hd),hb]
    simp [LatticeExact.center]
  have h0 : vectorEq (center u e r) 0 = 0 := by
    funext i
    simp [vectorEq,flux,LatticeExact.center]
  rw [hv,h0,sub_self,residual_zero] at hs
  simp only [scalarEq,zero_smul,pair_zero,sub_zero] at hs
  linarith only [hs,LatticeGauge.normSq B]

theorem unique (B : Tensor R) (hc : Complement B) (hb : divT chart B = 0)
    (he : pair (g (center u e r)).q B = 0) : B = 0 := by
  have h := control hd B hc hb
  rw [he,zero_pow (by decide : 2 ≠ (0:ℕ)),map_zero,mul_zero] at h
  exact norm_zero (le_antisymm h (LatticeGauge.normSq B))

#print axioms residual_zero
#print axioms divergence_difference
#print axioms control
#print axioms unique

end ADM.Quantum.Osgood.Static
