import WeightDomainEval
import HJTilt
import HJCyclic

/-! # A label criterion for a common invariant constraint domain

We require actual polynomial identities to survive evaluation. The label
criterion handles differential operators and multiplication independently. -/
noncomputable section
namespace ADM.Quantum.Weight
open TorusSpace Wheeler HJ
open Wheeler.Poly (Uses ev)
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 190000

def Killed (G : L → Prop) (r : L → ℝ) (a : L) := G a ∧ r a = 0
def Vanish (G : L → Prop) (r : L → ℝ) (p : Poly L) := Uses G p ∧ ev r p = 0

structure Stable (G : L → Prop) (r : L → ℝ) : Prop where
  consistent : Consistent G r
  zero : Killed G r 0
  shift : ∀ X a, G a → Killed G r ((tangent X).S a)
  metricShift : ∀ N M a, G a → Killed G r ((deform N M).S a)
  contraction : ∀ N a b, G a → G b → Killed G r (γ N a b)
  potential : ∀ (u : Interaction) Λ N, ∃ a b, Killed G r a ∧ Killed G r b ∧
    (normal u Λ N).U = a+b

variable {G : L → Prop} {r : L → ℝ}

theorem vanish_delta {s : L → L} (hs : ∀ a, G a → Killed G r (s a)) {p : Poly L}
    (hp : Uses G p) : Vanish G r (Poly.delta s p) := by
  induction p with
  | lit => exact ⟨trivial,rfl⟩
  | atom a => exact hs a hp
  | add _ _ ih ik =>
    exact ⟨⟨(ih hp.1).1,(ik hp.2).1⟩,by simp [(ih hp.1).2,(ik hp.2).2]⟩
  | mul _ _ ih ik =>
    exact ⟨⟨⟨(ih hp.1).1,hp.2⟩,hp.1,(ik hp.2).1⟩,by simp [(ih hp.1).2,(ik hp.2).2]⟩

theorem Stable.vanish_gamma (h : Stable G r) (N : R) {p q : Poly L}
    (hp : Uses G p) (hq : Uses G q) : Vanish G r (Poly.gamma (γ N) p q) := by
  induction p with
  | lit => exact ⟨trivial,rfl⟩
  | atom a => exact vanish_delta (fun b hb => h.contraction N a b hp hb) hq
  | add _ _ ih ik =>
    exact ⟨⟨(ih hp.1).1,(ik hp.2).1⟩,by simp [(ih hp.1).2,(ik hp.2).2]⟩
  | mul _ _ ih ik =>
    exact ⟨⟨⟨(ih hp.1).1,hp.2⟩,hp.1,(ik hp.2).1⟩,by simp [(ih hp.1).2,(ik hp.2).2]⟩

theorem Stable.vanish_kin (h : Stable G r) (N : R) {p : Poly L}
    (hp : Uses G p) : Vanish G r (Poly.kin (γ N) p) := by
  induction p with
  | lit | atom => exact ⟨trivial,rfl⟩
  | add _ _ ih ik =>
    exact ⟨⟨(ih hp.1).1,(ik hp.2).1⟩,by simp [(ih hp.1).2,(ik hp.2).2]⟩
  | mul a b ih ik =>
    have t := h.vanish_gamma N (p := a) (q := b) hp.1 hp.2
    exact ⟨⟨⟨⟨(ih hp.1).1,hp.2⟩,hp.1,(ik hp.2).1⟩,trivial,t.1⟩,
      by simp [(ih hp.1).2,(ik hp.2).2,t.2]⟩

theorem Stable.vanish_free (h : Stable G r) (N : R) {p : Poly L}
    (hp : Uses G p) : Vanish G r (Poly.H (γ N) 0 p) :=
  ⟨⟨⟨trivial,(h.vanish_kin N hp).1⟩,h.zero.1,hp⟩,by simp [h.zero.2,(h.vanish_kin N hp).2]⟩

#print axioms vanish_delta
#print axioms Stable.vanish_gamma
#print axioms Stable.vanish_kin
#print axioms Stable.vanish_free
end ADM.Quantum.Weight
