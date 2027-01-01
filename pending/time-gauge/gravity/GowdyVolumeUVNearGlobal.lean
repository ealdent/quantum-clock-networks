import GowdyVolumeUVNear

/-! # Local single-gate predictions fix all one-site transformations at all slices -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Rigidity
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
variable {w a b t k : ℝ} {n : ℕ}


open VolumeUVDirect (constLift constLift_ae)
open History (Kin)
open MeasureTheory Set
open Product (site)
variable {U : ℝ → ℝ → Op State} {S : Set ℝ} {T : State →L[ℂ] State}

variable {G : ℝ → ℝ}

variable {V : ℝ → ℝ → Op State} {c : ℝ}

theorem relative_intertwines (hu : Propagates U) (h : Multiplier (relative U V a b))
    (s : ℝ) (n : ℕ) (W : Op Oscillator) (x : State) :
    V a b (transported U s a n W x) = transported U s b n W (V a b x) := by
  have he := h.commutes (v := fun k => site ground n (rotated k s a n W))
    (hu.transported_ae s a n W) x
  apply (U b a).injective
  rw [hu.covariant]
  exact he

theorem Near.covariant (h : Near U V G) (hu : Propagates U) (hv : Composes V)
    (hG : Continuous G) (hg : ∀ t, G t ≠ 0)
    (a b s : ℝ) (n : ℕ) (W : Op Oscillator) (x : State) :
    V a b (transported U s a n W x) = transported U s b n W (V a b x) := by
  let f := fun t => V t b (transported U s t n W (V a t x))
  have hc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro t
    filter_upwards [h.relative_local hu hv hG hg t] with r hr
    dsimp only [f]
    rw [← hv r t b,relative_intertwines hu hr,hv a r t]
  simpa only [f,hv.self] using hc.apply_eq_of_preconnectedSpace a b

theorem Near.propagates (h : Near U V G) (hu : Propagates U) (hv : Composes V)
    (hG : Continuous G) (hg : ∀ t, G t ≠ 0) : Propagates V := by
  refine ⟨hv,fun a b n W x => ?_⟩
  have he := h.covariant hu hv hG hg a b a n W x
  have hz : transported U a a n W x = ArealFree.lift (site ground n W) x := by
    simp only [transported,LinearIsometryEquiv.trans_apply,hu.self]
  rw [hz] at he
  rw [he]
  exact hu.transported_ae a b n W (V a b x)

theorem near_iff (hu : Propagates U) (hv : Composes V)
    (hG : Continuous G) (hg : ∀ t, G t ≠ 0) :
    Near U V G ↔ ∃ L, Realizes V L := by
  rw [← propagates_iff]
  refine ⟨fun h => h.propagates hu hv hG hg,fun h a => ?_⟩
  exact Eventually.of_forall fun t n x => h.same hu t a n (push (G t)) x

#print axioms relative_intertwines
#print axioms Near.covariant
#print axioms Near.propagates
#print axioms near_iff

end ADM.Gowdy.VolumeUV.Rigidity
