import Formal.ClockTravel

/-!
Read only the position of the defect. No interval or color label is
retained. Compute all four entries of this measurement between the
constant and traveling waves.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate Real

def located (t : ZMod n) (z : Basis n q) := Wall.walls z.1 = {t}
def reduced (t : ZMod n) (u v : Wave n q) :=
  ∑ x, if located t x then conj (u x)*v x else 0
def amplitude (n : ℕ) [NeZero n] [Fact (2 < n)] :=
  constant n * ∑ a, profile n (baseRate n) a

theorem amplitude_pos : 0 < amplitude n := mul_pos (constant_pos _) (profile_sum_pos _)

theorem amplitude_sq : amplitude n ^ 2 = visibility n := by
  rw [amplitude,mul_pow,visibility,contrast,constant,inv_pow,Real.sq_sqrt (multiplicity_pos _).le,
    inv_mul_eq_div]

variable (b : Bool) (t : ZMod n)
variable (e : (n:ZMod q) ≠ 0)

theorem reverse_entry (u v : Wave n q) : reduced t v u = conj (reduced t u v) := by
  rw [reduced,reduced,map_sum]
  refine sum_congr rfl fun _ _ => ?_
  split <;> simp [mul_comm]

include e
omit [NeZero q] in
theorem localized (i : Wall.Index n q) (a : Shape n) :
    located t (coordinate (i,a)) ↔ i.1 = t := by
  change Wall.walls (Wall.texture i.1 i.2) = {t} ↔ _
  rw [Wall.one _ _ e,singleton_inj]

theorem reading (f g : Point n q → ℂ) : reduced t (pack f) (pack g) =
    ∑ c : ZMod q, ∑ a, conj (f ((t,c),a))*g ((t,c),a) := by
  rw [reduced,sum_legal e]
  · rw [Fintype.sum_prod_type]
    simp only [localized t e,locate_value e]
    rw [sum_eq_single t]
    · simp
    · intro j _ h; simp [h]
    simp
  intro z k
  simp [outside e _ k]

theorem mass_at (v : Wall.Index n q → ℂ)
    (p : ∀ i, Complex.normSq (v i) = (scale n q)^2)
    (u : Shape n → ℝ) (h : ∑ a, (u a)^2 = 1) :
    reduced t (pack (pattern v u)) (pack (pattern v u)) = 1/(n:ℂ) := by
  rw [reading t e]
  have d (i : Wall.Index n q) (a : Shape n) :
      conj (pattern v u (i,a)) * pattern v u (i,a) = ((scale n q)^2:ℝ) * ((u a)^2:ℝ) := by
    rw [mul_comm,Complex.mul_conj,pattern,map_mul,p,Complex.normSq_ofReal,
      Complex.ofReal_mul,← sq]
  have k : (q:ℝ) * (scale n q)^2 = 1/(n:ℝ) := by
    rw [eq_div_iff (by exact_mod_cast NeZero.ne n)]
    linarith only [scaling (n:=n) (q:=q)]
  simp only [d,← mul_sum,← Complex.ofReal_sum,h,Complex.ofReal_one,mul_one,sum_const,
    card_univ,ZMod.card,nsmul_eq_mul,← Complex.ofReal_natCast,← Complex.ofReal_mul,k,
    Complex.ofReal_div]

theorem rest_at : reduced t (rest n q) (rest n q) = 1/(n:ℂ) :=
  mass_at t e _ (fun _ => by rw [plain,Complex.normSq_ofReal,sq]) _ plain_unit

theorem travel_at : reduced t (travel b n q) (travel b n q) = 1/(n:ℂ) :=
  mass_at t e _ (fun _ => by rw [tone,map_mul,phase_unit,mul_one,Complex.normSq_ofReal,sq])
    _ (unit _)

theorem overlap_at : reduced t (rest n q) (travel b n q) =
    (amplitude n:ℂ) * phase b t / n := by
  rw [rest,travel,reading t e]
  have k : (n:ℂ)*(q:ℂ) * (scale n q:ℂ)^2 = 1 := by
    exact_mod_cast (scaling (n:=n) (q:=q))
  simp only [pattern,plain,tone,map_mul,Complex.conj_ofReal,← mul_sum,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul,amplitude,Complex.ofReal_mul,Complex.ofReal_sum]
  rw [eq_div_iff (by exact_mod_cast NeZero.ne n)]
  linear_combination (↑(constant n):ℂ) * phase b t *
    (∑ a, (profile n (baseRate n) a:ℂ)) * k

theorem complete (f : Point n q → ℂ) (u : Wave n q) :
    Readout.dot (pack f) u = ∑ t, reduced t (pack f) u := by
  rw [Readout.dot,sum_legal e]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [reduced,sum_legal e]
    · rw [Fintype.sum_prod_type,sum_eq_single i]
      · simp [localized i e]
      · intro j _ h; simp [localized i e,h]
      simp
    intro z k
    simp [outside e _ k]
  intro z k
  simp [outside e _ k]

theorem orthogonal : Readout.dot (rest n q) (travel b n q) = 0 := by
  unfold rest
  rw [complete e]
  change ∑ t, reduced t (rest n q) (travel b n q) = _
  simp only [overlap_at b _ e,← sum_div,← mul_sum,phase_total,mul_zero,zero_div]

end ClockNetwork.Resonance
