import TorusGravitonSymbolBase

/-! # Projection onto both independent standing quadratures -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open scoped Topology ContDiff ComplexConjugate
open Real (exp)
open AntiWick.Infinite (AllMode)
open AntiWick.Infinite.Packet (Labels)
open LatticeCharge (Site idx)
open LatticeAtlas (site envelope envelope_pos coefficient)
open TensorForm (Index K)
open TorusAtlas (Atlas Coord wave tone_apply weakCoord weaken)
open TorusAtlas.Clip (Plane Slots sqLength Window domain domain_iff data rawQ rawP sumLabel diffLabel)
open Noise (phasePoint energy point_mem clock_value)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {a s c r t m M C E : ℝ} {u : Atlas s c} {w : Window u a}
  {d : ChartState} {i : Site} {z : Labels}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

def part (i : Site) (x : Coord) : Coord :=
  bandRead x (.inr i) 0 • wave i 0 + bandRead x (.inr i) 1 • wave i 1

def mute (i : Site) (x : Coord) := x - part i x

def freeze (i : Site) (d : ChartState) : ChartState := (d.1,mute i d.2.1,mute i d.2.2)

theorem part_hom (i : Site) (x : Coord) : (part i x).1 = 0 := by simp [part,wave]

theorem part_selected (i : Site) (x : Coord) (k : Fin 2) :
    (part i x).2 (idx i k) = x.2 (idx i k) := by
  have h₀ : idx i 0 ≠ idx i 1 := by simp [idx]
  fin_cases k <;> simp [part,bandRead,coefficient,wave,tone_apply,h₀,Ne.symm h₀,
    mul_right_comm (envelope _), (envelope_pos _).ne']

theorem part_other (x : Coord) {j : Index} (h : site j ≠ i) :
    (part i x).2 j = 0 := by
  have he (k : Fin 2) : j ≠ idx i k := fun e => h (congrArg site e)
  simp [part,wave,tone_apply,he]

theorem mute_hom (i : Site) (x : Coord) : (mute i x).1 = x.1 := by simp [mute,part_hom]

theorem mute_selected (i : Site) (x : Coord) (k : Fin 2) :
    (mute i x).2 (idx i k) = 0 := by simp [mute,part_selected]

theorem mute_other (x : Coord) {j : Index} (h : site j ≠ i) :
    (mute i x).2 j = x.2 j := by simp [mute,part_other _ h]

theorem as_site {j : Index} (h : site j = i) : j = idx i j.2.2 := by rw [← h]; rfl

theorem mute_site (x : Coord) {j : Index} (h : site j = i) : (mute i x).2 j = 0 := by
  rw [as_site h,mute_selected]

theorem part_site (x : Coord) {j : Index} (h : site j = i) : (part i x).2 j = x.2 j := by
  rw [as_site h,part_selected]

theorem mute_mem {x : Coord} (i : Site) (h : ‖x.2‖ ≤ a) : ‖(mute i x).2‖ ≤ a := by
  have ha := (norm_nonneg _).trans h
  refine (BoundedContinuousFunction.norm_le ha).mpr (fun j => ?_)
  by_cases hj : site j = i
  · rwa [mute_site _ hj,norm_zero]
  rw [mute_other _ hj]
  exact (x.2.norm_coe_le_norm j).trans h

#print axioms part_selected
#print axioms part_other
#print axioms mute_mem

end ADM.Quantum.Osgood.Pair
