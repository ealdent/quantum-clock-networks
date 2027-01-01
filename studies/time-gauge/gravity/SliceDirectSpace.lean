import SliceDirectContinuity

/-! # Continuous graph contractions of the actual inverse field -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Direct
open MeasureTheory Pair Shift
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion.Moving (Segment)
open Quantum.Motion (Launch)
open Signal (segment)
open scoped BoundedContinuousFunction Classical

variable {s c a T ε r t h p : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State} {S : Finset X} {ψ : H}

open Family

theorem good_near {b : Bundle} {R : Surface} {x : X} (hg : Good b.patch {x} R) :
    ∀ᶠ y in 𝓝 x, Good b.patch {y} R := by
  filter_upwards [(hg x (Finset.mem_singleton_self x)).eventually_nhds] with y hy z hz
  simpa only [Finset.mem_singleton.mp hz] using hy

theorem slope_cont {F : X → ℝ} {x : X} (hf : ContDiffAt ℝ ∞ F x) :
    ContinuousAt (fun y => tiltCovector (slope F y)) x := by
  have hc : ContinuousAt (slope F) x :=
    continuousAt_pi.mpr fun i =>
      (hf.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply continuousAt_const
  exact continuousAt_const.prodMk_nhds hc.neg

variable (b : Gauge u) (q : Segment u a T ε γ) (hT : 0 < T)

theorem spacetime_joint :
    Continuous (fun z : V × V × V => spacetime b q hT z.1.1 z.1.2 z.2.1 z.2.2) := by
  simp only [spacetime,Family.field,Fiber.inverse_apply]
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun k _ =>
    ((Pair.component i).continuous.comp continuous_snd.fst).smul
      (((Pair.component k).continuous.comp continuous_snd.snd).smul
        ((upper_continuous b q hT i k).comp continuous_fst))

theorem spacetime_self (p v : V) (t : ℝ) (x : X) :
    IsSelfAdjoint (spacetime b q hT t x p v) := by
  simp only [spacetime,Family.field,Fiber.inverse_apply,IsSelfAdjoint,star_sum,
    star_smul,star_trivial,(Fiber.entry_selfAdjoint _ _ _ _ _).star_eq]

theorem spacetime_symm (t : ℝ) (x : X) (v w : V) :
    spacetime b q hT t x v w = spacetime b q hT t x w v :=
  Fiber.inverse_symm (upper_bounds b q hT x) (dual_at b q hT x t) x v w

def graphProbe (F : X → ℝ) (x : X) : Op H :=
  spacetime b q hT (F x) x (tiltCovector (slope F x)) (tiltCovector (slope F x))

theorem graphProbe_cont {F : X → ℝ} {x : X} (hf : ContDiffAt ℝ ∞ F x) :
    ContinuousAt (graphProbe b q hT F) x := by
  have hk := slope_cont hf
  let Y : X → V × V × V := fun y =>
    ((F y,y), tiltCovector (slope F y), tiltCovector (slope F y))
  have hm : ContinuousAt Y x :=
    (hf.continuousAt.prodMk_nhds continuousAt_id).prodMk_nhds (hk.prodMk_nhds hk)
  exact (spacetime_joint b q hT).continuousAt.comp (f := Y) hm

#print axioms good_near
#print axioms slope_cont
#print axioms spacetime_joint
#print axioms spacetime_self
#print axioms spacetime_symm
#print axioms graphProbe_cont

end Direct

end ADM.Slice
