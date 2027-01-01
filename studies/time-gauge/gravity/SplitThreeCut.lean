import SplitThreeWitness
import SplitFinite

/-! # Transfer every fixed commutator tree to common finite occupation cutoffs -/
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

open FiniteCut

def cutAction (e : E) (j : ℕ) := compress (cutoff j) (W.action e j)

def cutTree (j : ℕ) : SplitLimit.Tree Slot → End
  | .leaf e => cutAction e j
  | .fork l r => Repeat.act (cutTree j l) (cutTree j r)

/-- Agreement even with any fixed prefix of further constraints. -/
def Matched (x y : ℕ → Repeat.State) : Prop :=
  ∀ l : List E, ∀ᶠ j in atTop, (l.map (fun e => cutAction e j)).prod (x j) =
      (l.map (fun e => W.action e j)).prod (y j)

variable {x y u v : ℕ → Repeat.State}

theorem Matched.sub (a : Matched x y) (b : Matched u v) :
    Matched (fun j => x j - u j) (fun j => y j - v j) := by
  intro l
  filter_upwards [a l,b l] with j h k
  rw [map_sub,map_sub,h,k]

theorem Matched.smul (a : Matched x y) (z : ℂ) :
    Matched (fun j => z • x j) (fun j => z • y j) := by
  intro l
  filter_upwards [a l] with j h
  rw [map_smul,map_smul,h]

theorem Matched.leaf (a : Matched x y) (e : E) :
    Matched (fun j => cutAction e j (x j)) (fun j => W.action e j (y j)) := by
  intro l
  simpa only [List.map_append,List.map_cons,List.map_nil,List.prod_append,
    List.prod_cons,List.prod_nil,mul_one,Module.End.mul_apply] using a (l ++ [e])

theorem matched_tree (t : SplitLimit.Tree Slot) (a : Matched x y) :
    Matched (fun j => cutTree j t (x j)) (fun j => W.quantum j t (y j)) := by
  induction t generalizing x y with
  | leaf e => exact a.leaf e
  | fork r s ih ik =>
    simpa only [cutTree,W.quantum,act_def,LinearMap.smul_apply,LinearMap.sub_apply,
      Module.End.mul_apply] using ((ih (ik a)).sub (ik (ih a))).smul (-Complex.I)

theorem cutTree_agrees (t : SplitLimit.Tree Slot) (v : Repeat.State) :
    ∀ᶠ j in atTop, cutTree j t v = W.quantum j t v := by
  have h : Matched (fun _ => v) (fun _ => v) := fun l => eventually_product l v
  simpa only [List.map_nil,List.prod_nil,Module.End.one_apply] using matched_tree t h []

theorem cut_amplified : Amplified (fun j => cutTree j (.fork (C c) (.fork (C 1) (C c)))) :=
  normal_amplified.transfer (cutTree_agrees _)

#print axioms Matched.sub
#print axioms Matched.smul
#print axioms Matched.leaf
#print axioms matched_tree
#print axioms cutTree_agrees
#print axioms cut_amplified

end ADM.Split.Three
