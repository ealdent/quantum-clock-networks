import GowdyVolumeUVFuture

/-! # A continuous candidate need only match the observations in forward windows -/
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

open History (Dynamics)
variable {D E : Dynamics State}

theorem joint_apply (D : Dynamics State) {u v : ℝ → ℝ} {x : ℝ → State}
    (hu : Continuous u) (hv : Continuous v) (hx : Continuous x) :
    Continuous (fun t => D.U (u t) (v t) (x t)) :=
  D.joint.comp (hu.prodMk (hv.prodMk hx))

theorem Future.covariant (h : Future D.U E.U G) (hu : Propagates D.U)
    (hG : Continuous G) (hg : ∀ t, G t ≠ 0)
    (a b s : ℝ) (n : ℕ) (W : Op Oscillator) (x : State) :
    E.U a b (transported D.U s a n W x) = transported D.U s b n W (E.U a b x) := by
  let f := fun t => E.U t b (transported D.U s t n W (E.U a t x))
  have hc : Continuous f :=
    joint_apply E continuous_id continuous_const
      (joint_apply D continuous_const continuous_id
        ((ArealFree.lift (site ground n W)).continuous.comp
          (joint_apply D continuous_id continuous_const
            (joint_apply E continuous_const continuous_id continuous_const))))
  have he (t : ℝ) : ∀ᶠ r in 𝓝[>] t, f r = f t := by
    filter_upwards [h.relative_local hu E.comp hG hg t] with r hr
    dsimp only [f]
    rw [← E.comp r t b,relative_intertwines hu hr,E.comp a r t]
  simpa only [f,E.self] using right_constant hc he a b

theorem Future.propagates (h : Future D.U E.U G) (hu : Propagates D.U)
    (hG : Continuous G) (hg : ∀ t, G t ≠ 0) : Propagates E.U := by
  refine ⟨E.comp,fun a b n W x => ?_⟩
  have he := h.covariant hu hG hg a b a n W x
  have hz : transported D.U a a n W x = ArealFree.lift (site ground n W) x := by
    simp only [transported,LinearIsometryEquiv.trans_apply,hu.self]
  rw [hz] at he
  rw [he]
  exact hu.transported_ae a b n W (E.U a b x)

theorem future_iff (hu : Propagates D.U) (hG : Continuous G) (hg : ∀ t, G t ≠ 0) :
    Future D.U E.U G ↔ ∃ L, Realizes E.U L := by
  rw [← propagates_iff]
  refine ⟨fun h => h.propagates hu hG hg,fun h a => ?_⟩
  exact Eventually.of_forall fun t n x => h.same hu t a n (push (G t)) x

#print axioms joint_apply
#print axioms Future.covariant
#print axioms Future.propagates
#print axioms future_iff

end ADM.Gowdy.VolumeUV.Rigidity
