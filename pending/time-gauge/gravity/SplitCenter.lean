import SplitCenterStencil

/-! # Exact centered translations for arbitrary lattice charts and safe trees -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick TorusSpace Finset SplitADM
open SplitWick.Domain.Spatial (Translation)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

/-- Real polynomial identities preserve both the Wick operator and the
single-contraction symbol, so they also preserve exactness. -/
theorem Exact.of_eval_left {κ A : Type} [Fintype κ] [DecidableEq κ] [Ring A] [Algebra ℂ A]
    {n : ℕ} {P P' Q : Chart n κ} {F : Family (Addr n κ) A}
    (h : Exact F P Q) (hc : CCR (symp n) F) (he : ∀ x, P.eval x = P'.eval x) :
    Exact F P' Q := by
  have hb : ∀ x, (bracket (symp n) P Q).eval x = (bracket (symp n) P' Q).eval x := by
    rw [eval_bracket,eval_bracket,funext he]
    exact fun _ => rfl
  have hf : first F P Q = first F P' Q := by
    rw [←first_eq hc,←first_eq hc,Repeat.wick_ext F hb]
  rw [Exact,←Repeat.wick_ext F he,←hf]
  exact h

namespace Repeat
variable {X : Vec R}

theorem center_action (h : Translation X) (j : ℕ) :
    transport (centerWeight X (W.index j)) = W.action (centered X) j :=
  wick_ext _ (center_eval h)

theorem centered_exact (h : Translation X) (n : ℕ) (Q : Chart n Slot) :
    Exact (Fock n) (grid n (centered X)) Q :=
  (odd_exact _ (center_odd X n) Q).of_eval_left (W.quantum_law n Slot) (center_eval h)

end Repeat

namespace W

theorem Safe.with_centered {t : SplitLimit.Tree Slot} (ht : Safe t)
    {X : Vec R} (h : Translation X) : Safe (.fork (.leaf (centered X)) t) :=
  ⟨trivial,ht,fun j => Repeat.centered_exact h (index j) _⟩

theorem centered_form {X : Vec R} (h : Translation X) :
    form (centered X) = form (SplitADM.shift X) := by
  have he : target (centered X) = target (SplitADM.shift X) := centered_continuum h
  have hc := encodes (centered X)
  rw [he] at hc
  exact hc.unique (encodes _)

end W

#print axioms Exact.of_eval_left
#print axioms Repeat.center_action
#print axioms Repeat.centered_exact
#print axioms W.Safe.with_centered
#print axioms W.centered_form
end ADM.Split
