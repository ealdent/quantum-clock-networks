import ClockFlow.Triple
import ClockFlow.Links

/-! The inference from pair and triple tests to the full constraint,
including the reference and every payload, with the same listing for all. -/
noncomputable section
namespace ClockFlow
variable {P : Type*} [Fintype P] [DecidableEq P]
variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable {A L : Matrix P P ℂ} {r s f g t z : ℂ}

def solo (L : Matrix P P ℂ) := recenter L (fun i => L i i) 0

def localCoord (L : Matrix P P ℂ) (h : ℂ) (X w : P → E) : P → E :=
  fun i => X i + (L i i - h) • w i

theorem calibrate (ha : A * L = 1) (hl : L * A = 1) (h : ℂ)
    (o : E) (X : P → E) (wo : E) (w : P → E) :
    Closed A o X wo w ↔
      Balanced (center (solo L) h) (o + h • wo) (localCoord L h X w) wo w := by
  rw [closed_iff ha hl, recenter_iff L (fun i => L i i) 0, zero_smul, add_zero,
    recenter_iff (recenter L (fun i => L i i) 0) (fun _ => -h) h]
  unfold localCoord
  simp only [center, solo, add_smul, neg_smul, sub_eq_add_neg, add_assoc]

/-- Logical end-to-end statement. The choice of E is unrestricted.
No hypothesis on w is needed, so it applies to all simultaneous
independent local detunings, even noncommuting ones. -/
theorem resonance (ha : A * L = 1) (hl : L * A = 1)
    (n : 4 ≤ Fintype.card P)
    (pairs : Pairs (solo L) r s f g) {p q : P} (hp : p ≠ q)
    (test : Triples (center (solo L) (mean (solo L p q) (solo L q p))) t z)
    (ht : t ≠ 0) :
    let h := mean (solo L p q) (solo L q p)
    let c := halfGap (solo L p q) (solo L q p)
    (c = 0 ∧ ∀ (o : E) X wo w, Closed A o X wo w ↔
      wo + ∑ i, w i = 0 ∧ ∀ i, localCoord L h X w i = o + h • wo) ∨
    (c ≠ 0 ∧ ∃ l, Line (center (solo L) h) c l ∧
      ∀ (o : E) X wo w, Closed A o X wo w ↔
        Links c (localCoord L h X w) w l
          (o + h • wo + c • wo) (o + h • wo - c • wo)) := by
  intro h c
  rcases reconstruct n pairs hp test ht with ⟨ec,hb⟩ | ⟨nc,l,el⟩
  · left
    refine ⟨ec, fun o X wo w => ?_⟩
    rw [calibrate ha hl h, hb, zero_iff]
  · right
    exact ⟨nc,l,el,fun o X wo w =>
      (calibrate ha hl h o X wo w).trans (el.ring nc _ _ _ _)⟩

end ClockFlow
