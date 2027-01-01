import NormalResolveStep

/-! # A finite obstruction at one frequency, with no uniform bound on other states -/
noncomputable section
namespace ADM.Quantum.NormalField.Resolution
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000
variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {j : D →ₗ[ℂ] E} {B P Q T : Op D} {x z w : D} {a b : ℝ}

/-- These are equations on one vector, only at m+1 indicated scales. -/
def Grid (Q : Op D) (x : D) (t r : ℝ) (m : ℕ) : Prop :=
  ∃ z : ℕ → D, ∀ i, i ≤ m → Solves (((r^i*t:ℝ):ℂ) • Q) x (z i)

theorem scaled (rate : move B Q = (a:ℂ) • Q) (r : ℝ) :
    move B ((r:ℂ) • Q) = (a:ℂ) • ((r:ℂ) • Q) := by rw [move_smul,rate,smul_comm]

theorem climb (t : Sym j Q) (s : Sym j B) (rate : move B Q = (a:ℂ) • Q)
    (ha : 0 < a) (hx : ‖j x‖ = 1) {r c : ℝ} (hr : 1 ≤ r)
    (m : ℕ) (z : ℕ → D)
    (g : ∀ i, i ≤ m → Solves (((r^i*c:ℝ):ℂ) • Q) x (z i)) :
    signal j x (z 0) - signal j x (z m) ≤ (m:ℝ) * (r * (‖j (B x)‖/a)) := by
  suffices ∀ i : ℕ, i ≤ m →
      signal j x (z 0) - signal j x (z i) ≤ (i:ℝ) * (r * (‖j (B x)‖/a))
      from this m le_rfl
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have h := g (i+1) hi
    rw [pow_succ',mul_assoc,Complex.ofReal_mul,← smul_smul] at h
    have e := step (t.scale _ (Complex.conj_ofReal _)) s (scaled rate _) ha hx hr
      (g i (by omega)) h
    rw [Nat.cast_succ]
    linarith only [e,ih (by omega)]

theorem finite_cost (q : Sym j Q) (s : Sym j B) (p : Sym j P)
    {r c : ℝ} (hr : 1 ≤ r) (hc : 0 ≤ c) (m : ℕ)
    (heat : move B Q = (((r^2:ℝ):ℂ)) • Q)
    (translation : move P Q = (b:ℂ) • (1:Op D)) (endRate : b * (r^m*c) = r)
    (hx : ‖j x‖ = 1) (g : Grid Q x c r m) :
    1 ≤ c * ‖j (Q x)‖ + ((m:ℝ)+2) * ‖j (B x)‖/r + 2 * ‖j (P x)‖/r := by
  obtain ⟨z,h⟩ := g
  have hp := zero_lt_one.trans_le hr
  have ha := sq_pos_of_pos hp
  have u := h 0 (Nat.zero_le _)
  rw [pow_zero,one_mul] at u
  have first := lost u (q.scale _ (Complex.conj_ofReal _)) hx
  rw [LinearMap.smul_apply,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hc] at first
  have e := climb q s heat ha hx hr m z h
  have last := h m le_rfl
  have t := q.scale (((r^m*c:ℝ):ℂ)) (Complex.conj_ofReal _)
  have v := shell last t hx s (scaled heat _) ha
  have hP : move P ((((r^m*c:ℝ):ℂ)) • Q) = (r:ℂ) • (1:Op D) := by
    rw [move_smul,translation,smul_smul,mul_comm,← Complex.ofReal_mul,endRate]
  have l := fine last t hx p hP hp
  have bd : ‖j (B x)‖/r^2 ≤ ‖j (B x)‖/r :=
    div_le_div_of_nonneg_left (norm_nonneg _) hp (by nlinarith)
  have id : r * (‖j (B x)‖/r^2) = ‖j (B x)‖/r := by field_simp
  rw [id] at e
  rw [mul_div_assoc ((m:ℝ)+2)]
  linarith only [first,e,v,l,bd]
#print axioms scaled
#print axioms climb
#print axioms finite_cost
end ADM.Quantum.NormalField.Resolution
