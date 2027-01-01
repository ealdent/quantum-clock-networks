import HalfDualBridge

/-! # A filtration by the number of leading potential factors

The degree is a bound on a presentation. Negative weights may occur
in arbitrary multiplicity without increasing it. A kinetic contraction
never introduces a new leading factor.
-/
noncomputable section
namespace ADM.Quantum.Half.Dual
open TorusSpace Wheeler HJ Weight
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1040000

inductive Degree (v : Interaction) : ℕ → Wave → Prop
  | base (n : ℕ) : Degree v n seed
  | add {n p q} : Degree v n p → Degree v n q → Degree v n (p+q)
  | scale {n p} (c : ℂ) : Degree v n p → Degree v n (c • p)
  | low {n p a} : Low a → Degree v n p → Degree v n (mult a p)
  | high {n p} (f : R) : Degree v n p → Degree v (n+1) (mult (generator v f) p)

namespace Degree
variable {v : Interaction} {p q : Wave} {n : ℕ} {a : L}

theorem zero (v : Interaction) (n : ℕ) : Degree v n 0 := by
  simpa only [zero_smul] using scale 0 (base (v := v) n)

theorem mem (h : Degree v n p) : p ∈ domain (Allowed v) := by
  induction h with
  | base _ => exact seed_mem _
  | add _ _ hp hq => exact (domain _).add_mem hp hq
  | scale c _ hp => exact (domain _).smul_mem c hp
  | low a _ hp => exact mult_mem (.inl a) hp
  | high f _ hp => exact mult_mem (generator_allowed v f) hp

theorem succ (h : Degree v n p) : Degree v (n+1) p := by
  induction h with
  | base _ => exact base _
  | add _ _ hp hq => exact hp.add hq
  | scale c _ hp => exact hp.scale c
  | low a _ hp => exact low a hp
  | high f _ hp => exact high f hp

theorem mono {m : ℕ} (h : Degree v n p) (e : n ≤ m) : Degree v m p := by
  induction m, e using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact ih.succ

theorem covers (p : Space v) : ∃ n, Degree v n p.val := by
  refine Weight.induction (fun p => ∃ n, Degree v n p.val) ?_ ?_ ?_ ?_ p
  · exact ⟨0,base _⟩
  · rintro b c ⟨k,hk⟩ ⟨l,hl⟩
    exact ⟨max k l,add (hk.mono (le_max_left _ _)) (hl.mono (le_max_right _ _))⟩
  · rintro x b ⟨k,hk⟩
    exact ⟨k,scale x hk⟩
  · rintro a ha q ⟨k,hk⟩
    rw [insert_val]
    rcases ha with hl | ⟨f,e⟩
    · exact ⟨k,low hl hk⟩
    · have eq : mult a q.val = mult (generator v f) q.val := by
        apply Subtype.ext
        funext z
        rw [mult_apply,mult_apply,← ofLabel_eval,e,ofLabel_eval]
      rw [eq]
      exact ⟨k+1,high f hk⟩

theorem mul_low (h : Degree v n p) (b : domain Low) :
    Degree v n (waveMul b.val p) := by
  refine Weight.induction (fun b => Degree v n (waveMul b.val p)) ?_ ?_ ?_ ?_ b
  · change Degree v n (waveMul seed p)
    rwa [waveMul_comm,waveMul_seed]
  · intro x y hx hy
    have e : waveMul (x+y).val p = waveMul x.val p + waveMul y.val p := by
      apply Subtype.ext
      funext z
      simp only [Submodule.coe_add,Pi.add_apply,waveMul_apply,add_mul]
    rw [e]
    exact hx.add hy
  · intro c x hx
    have e : waveMul (c • x).val p = c • waveMul x.val p := by
      apply Subtype.ext
      funext z
      simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,waveMul_apply,smul_eq_mul,mul_assoc]
    rw [e]
    exact scale c hx
  · intro a ha x hx
    rw [insert_val,← waveMul_atom,waveMul_assoc,waveMul_atom]
    exact low ha hx

#print axioms mem
#print axioms mono
#print axioms covers
#print axioms mul_low
end Degree
end ADM.Quantum.Half.Dual
