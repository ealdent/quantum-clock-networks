import SliceFluxLinear
import SliceFluxDeformEntry

/-! # Joint difference quotients commute with spatial differentiation -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
variable {F U : ℝ → Data} {G V : Data}

/-- A difference quotient with a smooth joint extension. In contrast to
    a pointwise derivative, this also controls the spatial curl. -/
def Expansion (F : ℝ → Data) (G : Data) : Prop :=
  ∃ B : ℝ → Data, Smooth B ∧ B 0 = G ∧ ∀ᶠ s : ℝ in 𝓝 0, F s = F 0 + s • B s

theorem Smooth.slot_read (hf : Smooth F) (i : Tidal.Slot) :
    Regular fun s => slot (F s) i := by
  cases i with
  | E j k => exact hf.1 j k
  | B j k => exact hf.2 j k

theorem Expansion.velocity (hf : Expansion F G) : Velocity F G := by
  obtain ⟨B,hb,h0,he⟩ := hf
  refine velocity_iff.mpr ?_
  intro i x
  apply ((hb.slot_read i x).continuousAt).congr
  filter_upwards [continuousAt_fst.tendsto.eventually he] with y hy
  by_cases h : y.1 = 0
  · simp only [h,h0,secant_zero]
  rw [secant_eval _ _ _ h,hy]
  cases i <;>
    simp only [slot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,
      Pi.smul_apply,map_add,map_smul,smul_eq_mul,add_sub_cancel_left,mul_div_cancel_left₀ _ h]

theorem Expansion.line (A D : Data) :
    Expansion (fun s : ℝ => A+s • D) D := by
  refine ⟨fun _ => D,Smooth.fixed _,rfl,Eventually.of_forall ?_⟩
  intro s
  simp

theorem Expansion.add (hf : Expansion F G) (hu : Expansion U V) :
    Expansion (fun s => F s + U s) (G+V) := by
  obtain ⟨B,hb,h0,he⟩ := hf
  obtain ⟨C,hc,h1,hf'⟩ := hu
  refine ⟨fun s => B s + C s,hb.add hc,congrArg₂ (· + ·) h0 h1,?_⟩
  filter_upwards [he,hf'] with s hs hk
  rw [hs,hk,smul_add]
  abel

theorem Expansion.curl (hf : Expansion F G) :
    Expansion (fun s => curlOp (F s)) (curlOp G) := by
  obtain ⟨B,hb,h0,he⟩ := hf
  refine ⟨fun s => curlOp (B s),hb.curl,congrArg curlOp h0,?_⟩
  filter_upwards [he] with s hs
  rw [hs,curl_line]
#print axioms Smooth.slot_read
#print axioms Expansion.velocity
#print axioms Expansion.line
#print axioms Expansion.add
#print axioms Expansion.curl

end ADM.Slice.GraphFlux
