import HalfLapseOperators

/-!
# Local multilinear expressions in a labelled family of lapses

The finite set records which inputs occur once in each nonzero term.
Only the lapse dependence is expanded. A fixed ADM coefficient may be
any element of the local differential algebra.
-/
noncomputable section
namespace ADM.Quantum.JetWard
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 930000

variable {ι : Type} [DecidableEq ι]

inductive Local : Finset ι → ((ι → R) → L) → Prop
  | zero (S : Finset ι) : Local S (fun _ => 0)
  | const (a : L) : Local ∅ (fun _ => a)
  | slot (i : ι) : Local {i} (fun f => region.constant (f i))
  | add {S : Finset ι} {a b : (ι → R) → L} : Local S a → Local S b →
      Local S (fun f => a f + b f)
  | neg {S : Finset ι} {a : (ι → R) → L} : Local S a → Local S (fun f => -a f)
  | mul {S T : Finset ι} {a b : (ι → R) → L} : Local S a → Local T b → Disjoint S T →
      Local (S ∪ T) (fun f => a f * b f)
  | deriv {S : Finset ι} {a : (ι → R) → L} (i : Fin 3) : Local S a →
      Local S (fun f => region.space.d i (a f))

namespace Local
variable {S T : Finset ι} {a b : (ι → R) → L}

theorem mul_left (ha : Local S a) (c : L) : Local S (fun f => c * a f) := by
  simpa only [Finset.empty_union] using (Local.const c).mul ha (Finset.disjoint_empty_left S)

theorem mul_right (ha : Local S a) (c : L) : Local S (fun f => a f * c) := by
  simpa only [Finset.union_empty] using ha.mul (Local.const c) (Finset.disjoint_empty_right S)

theorem smul (ha : Local S a) (r : ℝ) : Local S (fun f => r • a f) := by
  have e : (fun f => r • a f) = (fun f => (r • (1:L)) * a f) := by
    funext f
    apply region.extForm
    intro z
    rw [map_smul,map_mul,map_smul,map_one,smul_mul_assoc,one_mul]
  rw [e]
  exact ha.mul_left _

theorem sub (ha : Local S a) (hb : Local S b) : Local S (fun f => a f - b f) := by
  rw [show (fun f => a f - b f) = (fun f => a f + -b f) by funext f; ring]
  exact ha.add hb.neg

theorem sum {κ : Type} (s : Finset κ) (a : κ → (ι → R) → L)
    (h : ∀ k ∈ s, Local S (a k)) : Local S (fun f => ∑ k ∈ s, a k f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero _
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self _ _)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

#print axioms smul
#print axioms sub
#print axioms sum
end Local
end ADM.Quantum.JetWard
