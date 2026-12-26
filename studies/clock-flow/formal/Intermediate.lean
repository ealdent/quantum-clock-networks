import ClockFlow.WaveBound

/-! Reconstruct the entire chain of nested vector cuts without giving
positions to the law. Cuts are fixed by the two measured endpoints. -/
noncomputable section
namespace ClockFlow.Waves.Pair
open Real Module Interval
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s a b : ℝ} (p : Pair E s a b) (sat : shortfall s a b = 0)

def past (x : ℝ) := (shape s a x)⁻¹ • p.C.op x p.u
def future (x : ℝ) := (budget s a / (cosh s * shape s a x)) • p.C.op (1-x) p.v

include p sat in
theorem model : Model s a b := ⟨p.rate,p.left,p.right,sat⟩

include sat in
theorem raw (x : ℝ) :
    cosh s • p.C.op x p.u + budget s a • p.C.op (1-x) p.v =
      (cosh s*shape s a x) • p.w := by
  obtain ⟨q,h⟩ := p.forced sat
  have r := congrArg (p.C.op (1-x)) q
  rw [remainder,map_sub,map_smul,map_smul,map_sub,map_zero,p.base] at r
  have e := h x
  rw [map_sub,map_smul,p.base,map_sub,map_smul,p.base,mul_one,
    map_sub,map_smul,map_smul,p.base] at e
  have b' : budget s a = 1-a+a*cosh s^2 := by rw [budget,cosh_sq]; ring
  have d : cosh s * shape s a x =
      a*cosh s*cosh (s*x)+(1-a)*cosh (s*(1-x)) := by
    rw [shape_eq,mul_add,mul_div_cancel₀ _ (cosh_pos s).ne']
    ring
  rw [b'] at r ⊢
  rw [d]
  calc
    _ = cosh s • (p.C.op x p.u - a • cosh (s*x) • p.w) -
          ((1-a+a*cosh s^2) • (cosh (s*(1-x)) • p.w - p.C.op (1-x) p.v) -
          cosh s • p.C.op (1-x) (p.C.op 1 p.u)) +
          ((1-a+a*cosh s^2) • cosh (s*(1-x)) • p.w + cosh s • a • cosh (s*x) • p.w -
           cosh s • p.C.op (1-x) (p.C.op 1 p.u)) := by module
    _ = _ := by rw [r,e]; module

include sat in
theorem split (x : ℝ) : p.past x + p.future x = p.w := by
  have z := (p.model sat).positive x
  apply smul_right_injective E (mul_pos (cosh_pos s) z).ne'
  change (cosh s*shape s a x) • (p.past x + p.future x) = _
  rw [past,future,smul_add,smul_smul,smul_smul,mul_assoc,mul_inv_cancel₀ z.ne',mul_one,
    mul_div_cancel₀ _ (mul_pos (cosh_pos s) z).ne']
  exact p.raw sat x

theorem ordered {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    inner ℝ (p.past x) (p.future y) = 0 := by
  have e : inner ℝ (p.C.op x p.u) (p.C.op (1-y) p.v) = 0 := by
    rw [← p.C.symm]
    apply (mul_eq_zero.mp (show 2 * inner ℝ (p.C.op (1-y) (p.C.op x p.u)) p.v = 0 by
      rw [← real_inner_smul_left,p.C.add,inner_add_left,
        p.apart _ (abs_le.mpr (by constructor <;> linarith)),
        p.apart _ (abs_le.mpr (by constructor <;> linarith)),zero_add])).resolve_left (by norm_num)
  rw [past,future,real_inner_smul_left,real_inner_smul_right,e,mul_zero,mul_zero]

theorem mass (x : ℝ) : inner ℝ (p.past x) p.w = Interval.cumulative s a x := by
  rw [past,real_inner_smul_left,p.read,Interval.cumulative]
  ring

include sat in
theorem nested {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    inner ℝ (p.past x) (p.past y) = Interval.cumulative s a x := by
  have k := p.mass x
  rw [← p.split sat y,inner_add_right,p.ordered hx h hy,add_zero] at k
  exact k

end ClockFlow.Waves.Pair
