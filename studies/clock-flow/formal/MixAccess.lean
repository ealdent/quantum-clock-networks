import ClockFlow.MixSector

/-! No additional logical operations appear from composing the
physical gates. Every allowed logical word lifts to a physical word. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
open RelativeCode
variable {L : Type*} [DecidableEq L] [Fintype L] {e : I → ℝ} {f : L → ℝ} {c : I → L}
  {C : Kit I} {U : Local I} {P : Local (L × I)} {z : ℂ}

theorem follow {V : Local I} {Q : Local (L × I)}
    (a : P * pair c = pair c * U) (b : Q * pair c = pair c * V) :
    P*Q * pair c = pair c * (U*V) := by
  rw [Matrix.mul_assoc,b,← Matrix.mul_assoc,a,Matrix.mul_assoc]

theorem decode (h : Sector C c P) :
    ∃ U, Made C U ∧ P * pair c = pair c * U := by
  induction h with
  | one => exact ⟨1,.one,by simp⟩
  | phase i p => exact ⟨_,.phase i p,local_mask c i _⟩
  | device u => exact ⟨_,.device u,extend_apply (pair_iso c) _⟩
  | mul _ _ a b =>
    obtain ⟨_,p,x⟩ := a
    obtain ⟨_,q,y⟩ := b
    exact ⟨_,p.mul q,follow x y⟩

theorem fixed_sector (c : I → L) :
    Made C U ↔ ∃ P, Sector C c P ∧ P * pair c = pair c * U := by
  constructor
  · intro h
    induction h with
    | one => exact ⟨1,.one,by simp⟩
    | phase i p => exact ⟨_,.phase i p,local_mask c i _⟩
    | device u => exact ⟨_,.device u,extend_apply (pair_iso c) _⟩
    | mul _ _ a b =>
      obtain ⟨_,p,x⟩ := a
      obtain ⟨_,q,y⟩ := b
      exact ⟨_,p.mul q,follow x y⟩
  rintro ⟨P,h,k⟩
  obtain ⟨V,v,w⟩ := decode h
  have z := congrArg (fun M => (pair c)ᴴ * M) (w.symm.trans k)
  simp only [← Matrix.mul_assoc,pair_iso,Matrix.one_mul] at z
  exact z ▸ v

theorem physical_iff (m : ∀ i, e i=f (c i)) :
    (∃ P, Sector C c P ∧ Reversible P ∧
      Meter.Across (matchCharge e f) (matchCharge e f) P ∧ P * pair c = pair c * U) ↔
    Reversible U ∧ ∃ D, Route C D ∧ ∀ ⦃i j⦄, U i j ≠ 0 → D i j := by
  rw [← decide_support,fixed_sector c]
  constructor
  · rintro ⟨P,h,_,_,g⟩
    exact ⟨P,h,g⟩
  rintro ⟨P,h,g⟩
  exact ⟨P,h,(h.physical m).1,(h.physical m).2,g⟩

end ClockFlow.Mixing
