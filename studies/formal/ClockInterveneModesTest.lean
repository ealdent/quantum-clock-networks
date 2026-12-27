import Formal.ClockInterveneDial

/-! Exactly when can a locally conserving comparison change under
the two equal switch settings? If one matched pair of coherences
exists, there is a quantitative witness. Otherwise a *single* product
of stationary sources matches all the tests and settings. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

variable {A B C D : Type}

namespace Laws
variable (J : Laws A B C D)
variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]

/-- A pair of possibly mixed sources produces a gap. At most two
choices of the local comparison phases need be considered. -/
theorem witnessed {ρ : Table (A × B)} {τ : Table (C × D)} (s : State ρ) (u : State τ)
    {x y : Lab A B C D} (w : J.transition ρ τ x y) :
    let f := J.showState ρ τ (J.scaleFor x y)
    ∃ P Q, Available J.firstSite P ∧ Available J.secondSite Q ∧
      0 < 2 * ‖ρ (order x).1 (order y).1‖ * ‖τ (order x).2 (order y).2‖ ∧
      2 * ‖ρ (order x).1 (order y).1‖ * ‖τ (order x).2 (order y).2‖ ≤
        agree (f false false) P Q - agree (f true true) P Q := by
  intro f
  have ⟨⟨l,r⟩,e,h,k⟩ := w
  have ne : x ≠ y := fun z => e (by rw [z])
  have d : f false false x y ≠ f true true x y := by
    apply sub_ne_zero.mp
    dsimp only [f]
    rw [J.flips w]
    exact mul_ne_zero (by norm_num) (mul_ne_zero h k)
  obtain ⟨P,Q,a,b,g⟩ := entry_detected (J.normal s u _ false false)
    (J.normal s u _ true true) ne l r d
  refine ⟨P,Q,a,b,mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr h)) (norm_pos_iff.mpr k),?_⟩
  rw [J.flips w,norm_mul,norm_mul,norm_ofNat,← mul_assoc] at g
  exact g

/-- No restriction on communication in *processing the final classical
answers*. These identities already hold per pair of local effects. -/
theorem visible_weight {f g : Table (Lab A B C D)}
    (same : ∀ x y, J.sameLocal x y → f x y = g x y)
    {P : Table (A × C)} {Q : Table (B × D)}
    (p : Invariant J.firstSite P) (q : Invariant J.secondSite Q) :
    weight f (tensor P Q) = weight g (tensor P Q) := by
  unfold weight
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases a : J.firstSite y.1 = J.firstSite x.1
  · by_cases b : J.secondSite y.2 = J.secondSite x.2
    · rw [same x y ⟨a.symm,b.symm⟩]
    simp [tensor,withProgram,q _ _ b]
  simp [tensor,withProgram,p _ _ a]

/-- One alternative is enough across all switch angles, settings and
all invariant local effects. It uses the same two source dimensions. -/
theorem fallback {ρ : Table (A × B)} {τ : Table (C × D)} (n : ¬ J.active ρ τ)
    (t : ℝ) (a b : Bool) {P : Table (A × C)} {Q : Table (B × D)}
    (p : Invariant J.firstSite P) (q : Invariant J.secondSite Q) :
    weight (J.showState (cut J.clocks ρ) (cut J.meters τ) t a b) (tensor P Q) =
    weight (J.showState ρ τ t a b) (tensor P Q) := by
  refine J.visible_weight (fun x y h => ?_) p q
  rw [J.simple,J.simple]
  exact congrArg (_ * ·) (J.invisible n h)

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
theorem constant {ρ : Table (A × B)} {τ : Table (C × D)}
    (s : Invariant J.clocks ρ) (t : ℝ) :
    J.showState ρ τ t false false = J.showState ρ τ t true true := by
  funext x y
  rw [J.simple,J.simple,joined,joined]
  by_cases h : J.clocks (order x).1 = J.clocks (order y).1
  · unfold clocks at h
    simp only [h,Pulse.wave_unit]
    simp [gates,adjust]
  simp only [s _ _ h,zero_mul,mul_zero]

theorem same_agreement {f g : Table (Lab A B C D)}
    (same : ∀ {P Q}, Invariant J.firstSite P → Invariant J.secondSite Q →
      weight f (tensor P Q) = weight g (tensor P Q))
    {P : Table (A × C)} {Q : Table (B × D)}
    (p : Available J.firstSite P) (q : Available J.secondSite Q) :
    agree f P Q = agree g P Q := by
  simp only [agree,Pulse.aligned,reports,Pulse.split_weight]
  rw [same (lawful p false) (lawful q false),same (lawful p true) (lawful q true)]

theorem criterion {ρ : Table (A × B)} {τ : Table (C × D)} (s : State ρ) (u : State τ) :
    J.active ρ τ ↔ ∃ t P Q, Available J.firstSite P ∧ Available J.secondSite Q ∧
      agree (J.showState ρ τ t false false) P Q > agree (J.showState ρ τ t true true) P Q := by
  constructor
  · rintro ⟨x,y,w⟩
    obtain ⟨P,Q,a,b,p,h⟩ := J.witnessed s u w
    exact ⟨_,P,Q,a,b,sub_pos.mp (p.trans_le h)⟩
  rintro ⟨t,P,Q,a,b,h⟩
  by_contra n
  have f (i j : Bool) := J.same_agreement (J.fallback n t i j) a b
  rw [← f,← f true true,J.constant (fixed J.clocks ρ)] at h
  exact lt_irrefl _ h
end Laws

end ClockNetwork.Intervene.Visibility
