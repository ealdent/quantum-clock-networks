import GowdyVolumeUVFixedClass
import GowdyVolumeUVInfer

/-! # Inferring a local scalar ambiguity from agreement on the single gate -/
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

def Composes (V : ℝ → ℝ → Op State) : Prop :=
  ∀ a b c x, V b c (V a b x) = V a c x

theorem Composes.self (hv : Composes V) (a : ℝ) (x : State) : V a a x = x :=
  (V a a).injective (hv a a a x)

def relative (U V : ℝ → ℝ → Op State) (a b : ℝ) : State →L[ℂ] State :=
  ((V a b).trans (U b a)).toLinearIsometry.toContinuousLinearMap

theorem relative_apply (U V : ℝ → ℝ → Op State) (a b : ℝ) (x : State) :
    relative U V a b x = U b a (V a b x) := rfl

def Agrees (U V : ℝ → ℝ → Op State) (G : ℝ → ℝ) (a t : ℝ) : Prop :=
  ∀ n x, probe V a t n (G t) x = probe U a t n (G t) x

theorem relative_comm (hu : Propagates U) (hv : Composes V)
    (h1 : Agrees U V G a t) (h2 : Agrees U V G b t) (n : ℕ) (x : State) :
    relative U V a b (probe U a t n (G t) x) = probe U a t n (G t) (relative U V a b x) := by
  rw [relative_apply,relative_apply,← h1]
  have he : V a b (probe V a t n (G t) x) = probe V b t n (G t) (V a b x) := by
    rw [probe_apply,probe_apply,hv _ _ _ _,hv _ _ _ _]
  rw [he,h2]
  exact hu.covariant _ _ _ _ _ _

theorem accumulating {S : Set ℝ} (h : S ∈ 𝓝 a) : a ∈ closure (S \ {a}) := by
  rw [mem_closure_iff_nhdsWithin_neBot,diff_eq,nhdsWithin_inter_of_mem
    (mem_nhdsWithin_of_mem_nhds h)]
  infer_instance

/-- Agreement near each preparation slice. Its neighborhood may depend on that slice. -/
def Near (U V : ℝ → ℝ → Op State) (G : ℝ → ℝ) : Prop :=
  ∀ a, ∀ᶠ t in 𝓝 a, Agrees U V G a t

theorem Near.relative_local (h : Near U V G) (hu : Propagates U) (hv : Composes V)
    (hG : Continuous G) (hg : ∀ t, G t ≠ 0) (a : ℝ) :
    ∀ᶠ b in 𝓝 a, Multiplier (relative U V b a) := by
  obtain ⟨S,hS,hopen,ha⟩ := mem_nhds_iff.mp (h a)
  filter_upwards [hopen.mem_nhds ha] with b hb
  have hs : S ∩ {t | Agrees U V G b t} ∈ 𝓝 b := inter_mem (hopen.mem_nhds hb) (h b)
  have hf : Fixed U (S ∩ {t | Agrees U V G b t}) b G (relative U V b a) := by
    constructor
    · intro n x
      simpa only [probe_apply,hu.self] using relative_comm hu hv
        (mem_of_mem_nhds (h b) : Agrees U V G b b) (hS hb) n x
    · intro t ht n x
      exact relative_comm hu hv ht.2 (hS ht.1) n x
  exact hf.multiplier hu (accumulating hs) hG.continuousAt (hg b)

#print axioms Composes.self
#print axioms relative_apply
#print axioms relative_comm
#print axioms accumulating
#print axioms Near.relative_local

end ADM.Gowdy.VolumeUV.Rigidity
