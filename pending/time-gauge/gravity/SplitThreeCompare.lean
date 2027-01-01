import SplitThreeBeta
import SplitThreeCut

/-! # The obstruction survives finite compression and subtraction of the whole classical answer -/
noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
variable {n : ℕ}

open SplitWick.Wave.Cube (Frequency)

/-- Perform the whole lattice Poisson calculation first, then Wick order once. -/
def once (t : SplitLimit.Tree Slot) (j : ℕ) : End :=
  (W.model (W.index j) t).wick (W.system (W.index j) Slot)

theorem once_converges (t : SplitLimit.Tree Slot) :
    Wave.Converges (once t) (W.form t.expansion) := by
  have lim (q : Slot × Bool → R) := t.limit q
  simp only [t.continuum_expansion,←W.classical] at lim
  obtain ⟨A,hA,ha⟩ := W.matrix (fun n => W.model n t) _ (fun n => W.degrees n t) lim
  rw [←hA.unique (W.encodes t.expansion)]
  exact ha

theorem Amplified.no_sub {X Y : ℕ → End} (h : Amplified X)
    {B : Wave.Form Frequency Slot} (hy : Wave.Converges Y B)
    (A : Wave.Form Frequency Slot) : ¬ Wave.Converges (fun j => X j - Y j) A := by
  intro ha
  apply h.no_limit (A+B)
  intro u v
  have k := (ha u v).add (hy u v)
  simp only [LinearMap.sub_apply,←Grid.gram_add_right,sub_add_cancel] at k
  exact k

def normalTree : SplitLimit.Tree Slot := .fork (C c) (.fork (C 1) (C c))

/-- The defect between first quantizing and last quantizing has no form limit. -/
theorem wick_defect (A : Wave.Form Frequency Slot) :
    ¬ Wave.Converges (fun j => W.quantum j normalTree - once normalTree j) A :=
  normal_amplified.no_sub (once_converges normalTree) A

def cutBetaError (j : ℕ) : End := cutTree j (.fork (C 1) (C c)) - cutTree j (B 1 c)

theorem cut_error_entries (u v : Repeat.State) :
    Tendsto (fun j => Grid.gram u (cutBetaError j v)) atTop (𝓝 0) := by
  refine (beta_error_entries u v).congr' ?_
  filter_upwards [cutTree_agrees (.fork (C 1) (C c)) v,cutTree_agrees (B 1 c) v] with j h k
  rw [cutBetaError,LinearMap.sub_apply,h,k]
  rfl

theorem cut_response_amplified :
    Amplified (fun j => Repeat.act (cutTree j (C c)) (cutBetaError j)) := by
  apply beta_amplified.transfer
  intro v
  filter_upwards [cutTree_agrees normalTree v,cutTree_agrees (.fork (C c) (B 1 c)) v]
    with j h k
  rw [cutBetaError,map_sub,LinearMap.sub_apply,betaResponse,betaError,map_sub,LinearMap.sub_apply]
  exact congrArg₂ (· - ·) h k

#print axioms once_converges
#print axioms Amplified.no_sub
#print axioms wick_defect
#print axioms cut_error_entries
#print axioms cut_response_amplified

end ADM.Split.Three
