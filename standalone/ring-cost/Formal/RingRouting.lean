import Formal.RingPort

/-!
Decode the four retained sensing digits from incidence alone. In the
two-link geometry the two outer probes are both assigned digit 3.
Any additional sensing bits are also copies of digit 3 at the middle
group. The selected columns still span every required local port.
-/
noncomputable section
namespace RingRouting
open RingStation RingGraph RingWiring RingLocal RingObservation RingTensor RingGrid
open RingBundle RingRows RingSignal RingCode RingPort

def tag : Site × Site → Four
  | (.satP,.endA) => 0
  | (.endA,.satQ) | (.endC,.satQ) => 1
  | (.endC,.satP) | (.endA,.endC) => 2
  | _ => 3

variable {E L : Type} {R : RingHaar.Ring E} {X : Links E L}

def mapBits (R : RingHaar.Ring E) (g : E → Site) (i : E) := tag (route R g i)

def accessOne (p : Site) (x y u v : Four) :=
  visible p .satP .endA (hi x) (hi u) ∧ visible p .endA .satQ (lo x) (lo u) ∧
  visible p .endC .satP (hi y) (hi v) ∧ visible p .satQ .endC (lo y) (lo v)

def accessTwo (p : Site) (x y u v : Four) :=
  visible p .satP .endA (hi x) (hi u) ∧ visible p .endC .satQ (lo x) (lo u) ∧
  visible p .endA .endC (hi y) (hi v) ∧ visible p .satQ .hubB (lo y) (lo v) ∧
  visible p .hubB .satP (lo y) (lo v)

theorem one_routes (a : One R X) (i : E) :
    route R a.lab i = (.satP,.endA) ∨ route R a.lab i = (.endA,.satQ) ∨
    route R a.lab i = (.endC,.satP) ∨ route R a.lab i = (.satQ,.endC) ∨
    route R a.lab i = (.endC,.endC) := by
  by_cases h : i = a.a
  · exact .inl (h ▸ a.first)
  by_cases k : i = a.b
  · exact .inr (.inl (k ▸ a.second))
  by_cases q : i = a.c
  · exact .inr (.inr (.inl (q ▸ a.outerP)))
  by_cases t : i = a.d
  · exact .inr (.inr (.inr (.inl (t ▸ a.outerQ))))
  exact .inr (.inr (.inr (.inr (a.rest i h k q t))))

theorem two_routes (a : Two R X) (i : E) :
    route R a.lab i = (.satP,.endA) ∨ route R a.lab i = (.endC,.satQ) ∨
    route R a.lab i = (.endA,.endC) ∨ route R a.lab i = (.satQ,.hubB) ∨
    route R a.lab i = (.hubB,.satP) ∨ route R a.lab i = (.hubB,.hubB) := by
  by_cases h : i = a.a
  · exact .inl (h ▸ a.first)
  by_cases k : i = a.b
  · exact .inr (.inl (k ▸ a.second))
  by_cases q : i = a.t
  · exact .inr (.inr (.inl (q ▸ a.shared)))
  by_cases t : i = a.d
  · exact .inr (.inr (.inr (.inl (t ▸ a.outerQ))))
  by_cases w : i = a.c
  · exact .inr (.inr (.inr (.inr (.inl (w ▸ a.outerP)))))
  exact .inr (.inr (.inr (.inr (.inr (a.rest i h k q t w)))))

def oneGroup (a : One R X) (i : E) : Active .single :=
  ⟨a.lab i,by
    change (route R a.lab i).1 ∈ used .single
    rcases one_routes a i with h|h|h|h|h <;> rw [h] <;> decide⟩

def twoGroup (a : Two R X) (i : E) : Active .double :=
  ⟨a.lab i,by cases a.lab i <;> decide⟩

theorem one_onto (a : One R X) : Function.Surjective (mapBits R a.lab) := by
  intro n
  fin_cases n
  · exact ⟨a.a,by rw [mapBits,a.first]; rfl⟩
  · exact ⟨a.b,by rw [mapBits,a.second]; rfl⟩
  · exact ⟨a.c,by rw [mapBits,a.outerP]; rfl⟩
  · exact ⟨a.d,by rw [mapBits,a.outerQ]; rfl⟩

theorem two_onto (a : Two R X) : Function.Surjective (mapBits R a.lab) := by
  intro n
  fin_cases n
  · exact ⟨a.a,by rw [mapBits,a.first]; rfl⟩
  · exact ⟨a.b,by rw [mapBits,a.second]; rfl⟩
  · exact ⟨a.t,by rw [mapBits,a.shared]; rfl⟩
  · exact ⟨a.d,by rw [mapBits,a.outerQ]; rfl⟩

theorem one_sight (a : One R X) (p : Site) (x y u v : Four) :
    See p (route R a.lab) (fun i => digit x y (mapBits R a.lab i))
      (fun i => digit u v (mapBits R a.lab i)) ↔ accessOne p x y u v := by
  simp only [See,mapBits]
  constructor
  · intro h
    exact ⟨by have d := h a.a; rw [a.first] at d; exact d,
      by have d := h a.b; rw [a.second] at d; exact d,
      by have d := h a.c; rw [a.outerP] at d; exact d,
      by have d := h a.d; rw [a.outerQ] at d; exact d⟩
  · rintro ⟨a₁,a₂,a₃,a₄⟩ i
    rcases one_routes a i with h|h|h|h|h <;> rw [h]
    · exact a₁
    · exact a₂
    · exact a₃
    · exact a₄
    · rintro (e|e) <;> exact a₄ (.inr e)

theorem two_sight (a : Two R X) (p : Site) (x y u v : Four) :
    See p (route R a.lab) (fun i => digit x y (mapBits R a.lab i))
      (fun i => digit u v (mapBits R a.lab i)) ↔ accessTwo p x y u v := by
  simp only [See,mapBits]
  constructor
  · intro h
    exact ⟨by have d := h a.a; rw [a.first] at d; exact d,
      by have d := h a.b; rw [a.second] at d; exact d,
      by have d := h a.t; rw [a.shared] at d; exact d,
      by have d := h a.d; rw [a.outerQ] at d; exact d,
      by have d := h a.c; rw [a.outerP] at d; exact d⟩
  · rintro ⟨a₁,a₂,a₃,a₄,a₅⟩ i
    rcases two_routes a i with h|h|h|h|h|h <;> rw [h]
    · exact a₁
    · exact a₂
    · exact a₃
    · exact a₄
    · exact a₅
    · rintro (e|e) <;> exact a₄ (.inr e)

end RingRouting
