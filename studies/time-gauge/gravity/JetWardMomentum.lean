import JetWardProduct

/-! # Finite lapse dependence of the exact Euler momentum -/
noncomputable section
namespace ADM.Quantum.JetWard
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 235000
set_option maxHeartbeats 1090000

variable {ι : Type} [DecidableEq ι] {S T U : Finset ι} {a b : (ι → R) → L}

theorem Local.transpose (h : Local S a) : Transpose S a := by
  induction h with
  | zero => exact .fixed fun _ z v => region.velocity_const z v 0
  | const c => exact .const c
  | slot i => exact .fixed fun _ z v => region.velocity_const z v _
  | add _ _ h k => exact h.add k
  | neg _ h => exact h.neg
  | mul l m d h k => exact h.mul k l m d
  | deriv i _ h => exact h.deriv i

theorem Local.momenta (ha : Local S a) (j : J) :
    Local S (fun f => region.momenta (a f) j) := by
  obtain ⟨p,hp,ep⟩ := ha.transpose (.const 1) (Finset.disjoint_empty_right _)
  rw [Finset.union_empty] at hp
  have h (f : ι → R) (z : Q) : region.mom z (a f) =
      region.atPoint z (region.symmetrize (p f)) := by
    rw [Region.read_symm,← sub_eq_zero]
    apply pairing_separates
    intro v
    rw [map_sub,LinearMap.sub_apply,pairing_project,← ep,map_one,one_mul,region.euler,sub_self]
  have e : (fun f => region.momenta (a f) j) =
      (fun f => (2:ℝ)⁻¹ • (p f j + p f (region.flip j))) := by
    funext f
    apply region.extForm
    intro z
    exact congrFun (h f z) j
  rw [e]
  exact ((hp j).add (hp _)).smul _

#print axioms Local.transpose
#print axioms Local.momenta
end ADM.Quantum.JetWard
