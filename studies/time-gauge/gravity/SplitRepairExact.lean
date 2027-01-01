import SplitRepairLinear
import SplitRepairMixed

/-! # Exact pair brackets and constant translation insertions -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick TorusSpace Finset
open SplitWick.Domain.Spatial (Translation)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open Repeat SplitADM

variable {n : ℕ}

private def SingleQ (l : List (Addr n Slot)) := ∃ b, l = [b] ∧ b.2.2 = false

private theorem fit_center (X : Vec R) (s : Cell n) : Fits s MixedPair (centered X) := by
  have hq (a i j : I) : Fits s SingleQ (dq r1 a i j) := by
    apply fit_sym
    intro v
    exact Fits.step r1 a (Fits.field ⟨_,rfl,rfl⟩) (Fits.field ⟨_,rfl,rfl⟩)
  apply Fits.total
  intro i
  apply Fits.total
  intro j
  have h : Fits s SingleQ (Expr.total fun a => .mul (.coeff (X a)) (dq r1 a i j)) :=
    Fits.total fun a => (hq a i j).coeff_left _
  refine (fit_p s i j).mul h ?_
  rintro _ _ ⟨a,rfl,ha,_⟩ ⟨b,rfl,hb⟩
  exact ⟨a,b,rfl,by rw [ha,hb]; decide⟩

private theorem shift_pairs (X : Vec R) (s : Cell n) :
    (expand n (SplitADM.shift X) s).On MixedPair := by
  refine (fit_shift n X s).mono ?_
  rintro _ ⟨a,b,rfl,ha,hb,_⟩
  exact ⟨a,b,rfl,by rw [ha,hb]; decide⟩

theorem mixed_shift (n : ℕ) (X : Vec R) : (grid n (SplitADM.shift X)).On MixedPair :=
  Block.On.scale _ (Block.on_collect _ (fun s _ => shift_pairs X s))

theorem mixed_shiftFix (n : ℕ) (X : Vec R) : (grid n (shiftFix X)).On MixedPair := by
  apply Block.On.scale
  apply Block.on_collect
  intro s _
  rw [shiftFix,expand]
  exact (shift_pairs _ s).plus (fit_center _ s)

/-- The corrected term for a constant vector field has the exact Dirac
bracket with every Wick polynomial on the grid. -/
theorem shiftFix_exact {X : Vec R} (h : Translation X) (n : ℕ) (Q : Chart n Slot) :
    Exact (Fock n) (grid n (shiftFix X)) Q :=
  (centered_exact h n Q).of_eval_left (W.quantum_law n Slot)
    (fun x => (grid_shiftFix_translation h x).symm)

/-- Exactness against any fixed chart reduces precisely to the question
for the original mean-zero part of the shift. -/
theorem shiftFix_exact_iff (X : Vec R) (n : ℕ) (Q : Chart n Slot) :
    Exact (Fock n) (grid n (shiftFix X)) Q ↔
    Exact (Fock n) (grid n (SplitADM.shift (X - meanShift X))) Q := by
  have hc := centered_exact (meanShift_translation X) n Q
  constructor
  · intro hf
    refine (hf.plus (hc.scale (-1))).of_eval_left (W.quantum_law n Slot) ?_
    intro x
    rw [Block.eval_plus,Block.eval_scale,grid_shiftFix_split,Block.eval_plus,
      neg_one_mul,add_neg_cancel_right]
  intro hf
  exact (hf.plus hc).of_eval_left (W.quantum_law n Slot) fun x => (grid_shiftFix_split x X).symm

namespace W

theorem Safe.with_shiftFix {t : SplitLimit.Tree Slot} (ht : Safe t)
    {X : Vec R} (h : Translation X) : Safe (.fork (DFix X) t) :=
  ⟨trivial,ht,fun _ => shiftFix_exact h _ _⟩

theorem dc_fix (X : Vec R) (f : R) : Safe (.fork (DFix X) (C f)) :=
  ⟨trivial,trivial,fun j => (shiftFix_exact_iff X (index j) _).mpr
    ((dc (X - meanShift X) f).2.2 j)⟩

theorem dd_fix (X Y : Vec R) : Safe (.fork (DFix X) (DFix Y)) :=
  ⟨trivial,trivial,fun _ => mixed_exact (mixed_shiftFix _ X) (mixed_shiftFix _ Y)⟩

theorem brackets_fix (X Y : Vec R) (f g : R) :
    Wave.Converges (fun j => quantum j (.fork (C f) (C g))) (form (betaShift f g)) ∧
    Wave.Converges (fun j => quantum j (.fork (DFix X) (C f))) (form (normal (lapseRate X f))) ∧
    Wave.Converges (fun j => quantum j (.fork (DFix X) (DFix Y)))
      (form (shiftFix (chart.br X Y))) :=
  ⟨(cc f g).limit (CC f g),(dc_fix X f).limit (DC_fix X f),(dd_fix X Y).limit (DD_fix X Y)⟩

end W

#print axioms mixed_shift
#print axioms mixed_shiftFix
#print axioms shiftFix_exact
#print axioms shiftFix_exact_iff
#print axioms W.Safe.with_shiftFix
#print axioms W.dc_fix
#print axioms W.dd_fix
#print axioms W.brackets_fix
end ADM.Split
