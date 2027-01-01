import SliceFluxRecord
import SliceFluxDensity
import SliceFluxMarked

/-! # Varying detectors in the smooth spatial topology -/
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
open Tidal (Slot)

def Rows (F : ℝ → Data) (G : Data) : Prop :=
  ∀ i : Slot, JetVariation (fun s => slot (F s) i) (slot G i)

variable {F U : ℝ → Data} {G V : Data}

theorem rows_iff : Rows F G ↔
    (∀ j k, JetVariation (fun s => (F s).1 j k) (G.1 j k)) ∧
    (∀ j k, JetVariation (fun s => (F s).2 j k) (G.2 j k)) := by
  constructor
  · exact fun hf => ⟨fun j k => hf (.E j k),fun j k => hf (.B j k)⟩
  · rintro ⟨a,b⟩ i
    cases i with
    | E j k => exact a j k
    | B j k => exact b j k

theorem Rows.unique (hf : Rows F G) (hu : Rows F V) : G = V := by
  apply slot_ext
  intro i
  apply eval_ext
  intro x
  exact ((hf i).base.pointwise x).unique ((hu i).base.pointwise x)

theorem Rows.congr (hf : Rows F G) (e : F =ᶠ[𝓝 0] U) : Rows U G :=
  fun i => (hf i).congr (e.mono fun _ h => by dsimp only; rw [h])

theorem Rows.line (A B : Data) : Rows (fun s : ℝ => A+s • B) B := by
  rw [rows_iff]
  exact ⟨fun j k => JetVariation.line (A.1 j k) _,fun j k => JetVariation.line (A.2 j k) _⟩

theorem Rows.add (hf : Rows F G) (hu : Rows U V) :
    Rows (fun s => F s + U s) (G+V) := by
  intro i
  cases i with
  | E j k => exact (hf (.E j k)).add (hu (.E j k))
  | B j k => exact (hf (.B j k)).add (hu (.B j k))

theorem Rows.neg (hf : Rows F G) : Rows (fun s => -F s) (-G) := by
  intro i
  cases i with
  | E j k => exact (hf (.E j k)).neg
  | B j k => exact (hf (.B j k)).neg

theorem Rows.sub (hf : Rows F G) (hu : Rows U V) :
    Rows (fun s => F s - U s) (G-V) := by
  simpa only [sub_eq_add_neg] using hf.add hu.neg

theorem Rows.smul {u : ℝ → R} {v : R} (hf : Rows F G) (hu : JetVariation u v) :
    Rows (fun s => u s • F s) (v • F 0 + u 0 • G) := by
  intro i
  cases i with
  | E j k => exact hu.mul (hf (.E j k))
  | B j k => exact hu.mul (hf (.B j k))
#print axioms rows_iff
#print axioms Rows.unique
#print axioms Rows.congr
#print axioms Rows.line
#print axioms Rows.add
#print axioms Rows.neg
#print axioms Rows.sub
#print axioms Rows.smul

end ADM.Slice.GraphFlux
