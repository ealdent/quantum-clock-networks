import MultiLocal

/-! # Restrict a polynomial expression to a specified set of atoms -/
namespace Wheeler.Poly

variable {L : Type}

def Uses (G : L → Prop) : Poly L → Prop
  | lit _ => True
  | atom a => G a
  | add p q | mul p q => Uses G p ∧ Uses G q

theorem Uses.delta_id {G : L → Prop} {p : Poly L} (hp : Uses G p) :
    Uses G (delta id p) := by
  induction p with
  | lit => trivial
  | atom => exact hp
  | add _ _ ih iq => exact ⟨ih hp.1, iq hp.2⟩
  | mul _ _ ih iq => exact ⟨⟨ih hp.1, hp.2⟩, ⟨hp.1, iq hp.2⟩⟩

#print axioms Uses.delta_id
end Wheeler.Poly
