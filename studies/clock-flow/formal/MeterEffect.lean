import ClockFlow.MeterReadout

/-! The actual effects accessible to a stationary apparatus. If a
destructive measurement is allowed, a fixed energy output suffices. -/
noncomputable section
namespace ClockFlow.Meter
open Matrix Finset Flux
open scoped ComplexOrder ComplexConjugate
variable {I O : Type*} [Fintype I]

def effect (D : Double I) : Obs I := Matrix.of fun i j => ∑ a, D (j,a) (i,a)

theorem probability (D : Double I) (M : Obs I) :
    trace (act D M) = trace (M * effect D) := by
  change (∑ a, ∑ i, ∑ j, D (i,a) (j,a) * M i j) = _
  rw [sum_comm]
  simp only [trace,diag_apply,Matrix.mul_apply,effect,of_apply,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro a _
  ring

theorem locked {e : I → ℝ} {D : O → Double I} (h : Definite e D) (s : O) :
    Across e e (effect (D s)) := by
  intro i j n
  by_contra k
  apply n
  apply sum_eq_zero
  intro a _
  by_contra r
  have f := h s (j,a) (i,a) r
  change e j - e a = e i - e a at f
  exact k (by linarith)

theorem outcome_fixed {e : I → ℝ} {D : O → Double I}
    (h : Definite e D) (s : O) {M : Obs I} (m : Across e e M) :
    Across e e (act (D s) M) := by
  intro a b n
  by_contra k
  apply n
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  by_cases t : M i j = 0
  · simp [t]
  have z := m i j t
  have r : D s (i,a) (j,b) = 0 := by
    by_contra u
    have v : e i - e a = e j - e b := h s (i,a) (j,b) u
    exact k (by linarith)
  rw [r,zero_mul]

variable [DecidableEq I]

def reset (k : I) (M : Obs I) : Double I := Matrix.of fun x y =>
  if x.2 = k ∧ y.2 = k then M y.1 x.1 else 0

theorem correct (k : I) (M : Obs I) : effect (reset k M) = M := by
  ext i j : 1
  simp [effect,reset]

theorem reset_pos (k : I) {M : Obs I} (h : M.PosSemidef) : (reset k M).PosSemidef := by
  obtain ⟨G,z⟩ := gram_factor h
  let V : Matrix I (I × I) ℂ := Matrix.of fun l x => if x.2 = k then G l x.1 else 0
  suffices reset k M = Vᴴ * V by rw [this]; exact posSemidef_conjTranspose_mul_self _
  ext x y : 1
  by_cases a : x.2=k
  · by_cases b : y.2=k
    · simp [reset,V,a,b,z,Matrix.mul_apply,mul_comm]
    simp [reset,V,b,Matrix.mul_apply]
  simp [reset,V,a,Matrix.mul_apply]

variable [Fintype O] {e : I → ℝ} {F : O → Obs I}

theorem destructive (k : I) (pos : ∀ s, (F s).PosSemidef)
    (unit : ∑ s, F s = 1) (law : ∀ s, Across e e (F s)) :
    Instrument e (fun s => reset k (F s)) := by
  refine ⟨fun s => reset_pos k (pos s),?_,?_⟩
  · intro i j
    have h := congrArg (fun M : Obs I => M j i) unit
    simpa [Matrix.sum_apply,reset,one_apply,eq_comm] using h
  intro s x y n
  by_cases h : x.2=k ∧ y.2=k
  · have t : F s y.1 x.1 ≠ 0 := by simpa [reset,h.1,h.2] using n
    rw [gap,gap,h.1,h.2,law s _ _ t]
  simp only [reset,of_apply,if_neg h] at n
  exact False.elim (n rfl)

theorem allowed (k : I) (pos : ∀ s, (F s).PosSemidef) (unit : ∑ s, F s = 1) :
    (∃ D : O → Double I, Instrument e D ∧ ∀ s, effect (D s) = F s) ↔
    ∀ s, Across e e (F s) := by
  constructor
  · rintro ⟨D,h,f⟩ s
    rw [← f s]
    exact locked h.law s
  intro h
  exact ⟨_,destructive k pos unit h,fun s => correct k (F s)⟩

end ClockFlow.Meter
