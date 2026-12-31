import SliceFluxPatchTransfer
import SliceWeylFockRadiation

/-! # Finite vacuum variance for every smooth graph smearing -/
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
def weight (m : Label) := Real.sqrt (freq m.val.1 ^ 3 / 2)

theorem weight_pos (m : Label) : 0 < weight m := by
  have hp := freq_pos m.property
  unfold weight
  positivity

theorem weight_sq (m : Label) : weight m ^ 2 = freq m.val.1 ^ 3 / 2 := by
  have hp := freq_pos m.property
  exact Real.sq_sqrt (by positivity)

def phasor (a : Index → ℝ) (m : Label) : ℂ :=
  ⟨2 * weight m * a (m,false), 2 * weight m * a (m,true)⟩

def creator (T : R) (F : Data) (k : Tidal.Fock.Mode) : ℂ :=
  if h : k.1 ≠ 0 then phasor (fun i => coefficient T i F) ⟨k,h⟩ else 0

theorem creator_zero (T : R) (F : Data) (d : Fin 2) : creator T F (0,d) = 0 := by
  simp [creator]

theorem creator_val (T : R) (F : Data) (m : Label) :
    creator T F m.val = phasor (fun i => coefficient T i F) m := by
  simp only [creator,dif_pos m.property]

theorem phasor_sq (a : Index → ℝ) (m : Label) :
    ‖phasor a m‖^2 =
      2 * (freq m.val.1^3 * a (m,false)^2 + freq m.val.1^3 * a (m,true)^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,phasor]
  linear_combination 4 * (a (m,false)^2 + a (m,true)^2) * weight_sq m

set_option maxHeartbeats 240000 in
theorem creator_sum (h : Spacelike T) (F : Data) :
    Summable (fun k => ‖creator T F k‖^2) := by
  have hs (b : Bool) : Summable (fun m : Label =>
      freq m.val.1^3 * (coefficient T (m,b) F)^2) :=
    by
      have hi : Function.Injective (fun m : Label => (m,b)) := fun _ _ e => congrArg Prod.fst e
      have ht := (moments h F 3).comp_injective hi
      simpa only [Function.comp_def,ν] using ht
  have he : Summable (fun m : Label => ‖creator T F m.val‖^2) := by
    refine (((hs false).add (hs true)).mul_left 2).congr fun m => ?_
    rw [creator_val,phasor_sq]
  refine (Subtype.val_injective (p:=fun k : Tidal.Fock.Mode => k.1 ≠ 0) |>.summable_iff
    (f:=fun k => ‖creator T F k‖^2) (fun k hk => ?_)).mp he
  have hz : k.1 = 0 := Classical.byContradiction fun hn => hk ⟨⟨k,hn⟩,rfl⟩
  simp [creator,hz]

#print axioms weight_pos
#print axioms weight_sq
#print axioms creator_zero
#print axioms creator_val
#print axioms phasor_sq
#print axioms creator_sum

end ADM.Slice.GraphFlux
