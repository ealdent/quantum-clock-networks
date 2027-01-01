import SplitRepeatTop

/-! # One cutoff-independent zero-mode generator for all metric trace translations -/
noncomputable section
namespace ADM.Split.Repeat
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM
open SplitWick.Wave.Cube (scale frame Frequency side)
abbrev State := Grid.Poly Frequency Slot
abbrev End := Grid.Op Frequency Slot
def shiftTrace : End := - ∑ i : I, Grid.field scale (0,(i,i),true)

theorem trace_symmetric (u v : State) :
    Grid.gram (shiftTrace u) v = Grid.gram u (shiftTrace v) := by
  have h : ∀ S : Finset I, Grid.gram ((∑ i ∈ S, (Grid.field scale (0,(i,i),true) : End)) u) v =
      Grid.gram u ((∑ i ∈ S, (Grid.field scale (0,(i,i),true) : End)) v) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [Grid.gram]
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha,LinearMap.add_apply,LinearMap.add_apply,Grid.gram_add_left,
        Grid.gram_add_right,Grid.field_symmetric,ih]
  rw [shiftTrace,←neg_one_smul ℂ,LinearMap.smul_apply,LinearMap.smul_apply,
    Grid.gram_smul_left,Grid.gram_smul_right,map_neg,map_one,h]

theorem trace_field (k : Frequency) (i j : I) (b : Bool) :
    act shiftTrace (Grid.field scale (k,(i,j),b)) =
      (if k = 0 ∧ b = false ∧ i = j then 1 else 0) := by
  rw [act_flip,shiftTrace,map_neg,neg_neg,map_sum]
  simp only [act_def,Grid.ccr]
  by_cases hk : k = 0
  · subst k
    by_cases hij : i = j
    · subst j
      rw [Finset.sum_eq_single i]
      · cases b
        · have h : (scale:ℂ)^2 = 1/2 := by rw [←Complex.ofReal_pow,Wave.Cube.scale_sq]; norm_num
          simp only [Grid.C, ↓reduceIte,smul_smul, and_self]
          have hi : -Complex.I * (Complex.I * (scale:ℂ)^2 - -(Complex.I * (scale:ℂ)^2)) = 1 := by
            rw [h]; ring_nf; simp [Complex.I_sq]
          rw [hi,one_smul]
        · simp [Grid.C]
      · intro x _ hx
        simp [Grid.C,hx,Ne.symm hx]
      · simp
    · have h (a : I) : (a,a) ≠ (i,j) := by simp; grind
      simp [Grid.C,hij,h,fun a => (h a).symm]
  · simp [Grid.C,hk,Ne.symm hk]

theorem trace_system (j : ℕ) :
    Varies (W.system (W.index j) Slot) shiftTrace (diagStep (W.index j)) := by
  rintro ⟨s,⟨a,b⟩,q⟩
  change act shiftTrace ((frame (side j)).lift (Grid.field scale) (s,(a,b),q)) = _
  rw [Wave.Frame.lift,map_sum]
  simp only [map_smul,trace_field]
  have h0 : (0:Frequency) ∈ (frame (side j)).modes :=
    (Wave.Cube.odd_cube j _).mpr (by simp)
  rw [Finset.sum_eq_single_of_mem 0 h0]
  · have h : (frame (side j)).E s 0 = 1 := by
      change Wave.Cube.wave _ 0 = 1
      simp [Wave.Cube.wave,Wave.Cube.cas]
    cases q <;> by_cases hab : a = b <;> simp [h,diagStep,delta,hab]
  intro k _ hk
  simp [hk]

#print axioms trace_symmetric
#print axioms trace_field
#print axioms trace_system

end ADM.Split.Repeat
