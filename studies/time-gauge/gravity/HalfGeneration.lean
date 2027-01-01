import HalfDegreeK

/-! # Every test is a sum of a negative-weight polynomial and normal images

This is algebraic generation on the original configuration functions,
without any Hilbert norm or completion.
-/
noncomputable section
namespace ADM.Quantum.Half.Dual
open TorusSpace Wheeler HJ Weight
set_option synthInstance.maxHeartbeats 235000
set_option maxHeartbeats 1080000

variable {u : Interaction} {Λ : ℝ} {W : Submodule ℂ Wave}
  (low : domain Low ≤ W)
  (normal : ∀ N q, q ∈ domain (Allowed (effective u Λ)) → halfH u Λ N q ∈ W)
include low normal

private theorem sweep {n : ℕ} {p : Wave} (hp : Degree (effective u Λ) n p)
    (prev : ∀ m < n, ∀ q, Degree (effective u Λ) m q → q ∈ W) :
    ∀ b : domain Low, waveMul b.val p ∈ W := by
  induction hp with
  | base n =>
    intro b
    rw [waveMul_seed]
    exact low b.property
  | @add n p q _ _ ih jh =>
    intro b
    have e : waveMul b.val (p+q) = waveMul b.val p + waveMul b.val q := by
      apply Subtype.ext
      funext z
      simp only [waveMul_apply,Submodule.coe_add,Pi.add_apply,mul_add]
    rw [e]
    exact W.add_mem (ih prev b) (jh prev b)
  | @scale n p c _ ih =>
    intro b
    have e : waveMul b.val (c • p) = c • waveMul b.val p := by
      apply Subtype.ext
      funext z
      simp only [waveMul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
      ring
    rw [e]
    exact W.smul_mem c (ih prev b)
  | @low n p a ha _ ih =>
    intro b
    rw [← waveMul_atom,← waveMul_assoc,waveMul_comm b.val,waveMul_atom]
    exact ih prev (Weight.insert ha b)
  | @high n p f hp _ =>
    intro b
    rw [← waveMul_atom,← waveMul_assoc,waveMul_comm b.val,waveMul_assoc,
      waveMul_atom,Degree.split]
    have h := hp.mul_low b
    apply W.sub_mem (normal f _ h.mem)
    exact prev n (Nat.lt_succ_self _) _ ((h.kinetic f).add (Degree.low (subleading_low f) h))

theorem generate : domain (Allowed (effective u Λ)) ≤ W := by
  have all (n : ℕ) : ∀ p, Degree (effective u Λ) n p → p ∈ W := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p hp
      have k := sweep low normal hp ih (start Low)
      change waveMul seed p ∈ W at k
      rwa [waveMul_comm,waveMul_seed] at k
  intro p hp
  obtain ⟨n,hn⟩ := Degree.covers (v := effective u Λ) ⟨p,hp⟩
  exact all n _ hn

#print axioms generate
end ADM.Quantum.Half.Dual
