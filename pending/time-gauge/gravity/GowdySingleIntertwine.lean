import GowdySingleAmbient
import GowdySinglePOVM

/-! # Intertwining the bounded instrument and all its sequential outcomes -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

section

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
  {A J : Type} [Fintype A] [Fintype J] [Nonempty J]

theorem Dial.through (p : Dial E) (q : Dial F) (L : E →L[ℂ] F)
    (h : ∀ x, L (p.B x) = q.B (L x)) (b : Bool) (x : E) :
    L (p.kraus b x) = q.kraus b (L x) := by
  have hd (v : E) : L (p.den v) = q.den (L v) := by
    rw [den_apply,den_apply,map_add,h,h]
  have he : L (p.res x) = q.res (L x) := by
    have hz := hd (p.res x)
    rw [den_res] at hz
    rw [hz,res_den]
  cases b
  · rw [kraus_false,kraus_false,map_sub,←Complex.coe_smul,map_smul,he,Complex.coe_smul]
  rw [kraus_true,kraus_true,←Complex.coe_smul,map_smul,h,he,Complex.coe_smul]

omit [CompleteSpace E] [CompleteSpace F] in
theorem chain_through (p : Instrument A E) (q : Instrument A F) (L : E →L[ℂ] F)
    (h : ∀ j x, L (p.branch j x) = q.branch j (L x)) (n : ℕ) (t : Tape A n) (x : E) :
    L (chain p n t x) = chain q n t (L x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [chain,chain,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,ih,h]

theorem trials_through (p : J → Dial E) (q : J → Dial F) (L : E →L[ℂ] F)
    (h : ∀ j x, L ((p j).B x) = (q j).B (L x)) (n : ℕ) (t : Tape (J × Bool) n) (x : E) :
    L ((shots (trial p) n).branch t x) = (shots (trial q) n).branch t (L x) := by
  refine chain_through _ _ _ (fun j v => ?_) n t x
  simp only [trial,ContinuousLinearMap.smul_apply,←Complex.coe_smul,map_smul,
    (p j.1).through (q j.1) L (h j.1)]

theorem effect_through (p : Instrument A E) (U : Op E)
    (h : ∀ j x, U (p.branch j x) = p.branch j (U x)) (j : A) (x : E) :
    U (p.effect j x) = p.effect j (U x) := by
  apply ext_inner_right ℂ
  intro y
  obtain ⟨y,rfl⟩ := U.surjective y
  rw [U.inner_map_map,p.effect_inner,p.effect_inner,←h,←h,U.inner_map_map]

end

#print axioms trials_through
#print axioms effect_through

end ADM.Gowdy.Single
