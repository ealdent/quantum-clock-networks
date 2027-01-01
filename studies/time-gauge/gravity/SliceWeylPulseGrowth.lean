import SliceWeylPulseBase

/-! # Entire vectors for massless fields on the radiative core -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Pulse
open Filter Set
open Bounded
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000
variable {n N : ℕ} {a b : Mode → ℂ} {x : Core}

theorem growth_add (A : ℝ) (n k l : ℕ) :
    growth A n (k+l) = growth A (n+k) l * growth A n k := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc,growth_succ,ih,growth_succ,Nat.cast_add,Nat.cast_add,add_assoc,mul_assoc]

theorem growth_mono {A B : ℝ} (h : A ≤ B) (n k : ℕ) :
    growth A n k ≤ growth B n k :=
  Finset.prod_le_prod (fun _ _ => Real.sqrt_nonneg _) (fun _ _ =>
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h (by positivity)))

private def major (A : ℝ) (n : ℕ) (r : ℝ) (k : ℕ) : ℝ :=
  r^k / (k.factorial : ℝ) * growth A n k

private theorem major_nonneg (A : ℝ) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    0 ≤ major A n r k :=
  mul_nonneg (by positivity) (growth_nonneg _ _ _)

private theorem major_step {A : ℝ} (hA : 0 ≤ A) (n : ℕ) (r : ℝ) (k : ℕ) :
    ((k:ℝ)+1) * major A n r (k+1)^2 ≤
      r^2 * A * (4*(n:ℝ)+6) * major A n r k ^ 2 := by
  have he : 4*((n:ℝ)+k)+2 ≤ ((k:ℝ)+1)*(4*(n:ℝ)+6) := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) n, Nat.cast_nonneg (α:=ℝ) k,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) k)]
  unfold major
  rw [growth_succ,mul_pow,mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ((k:ℝ)+1) * ((r^(k+1) / (↑((k+1).factorial):ℝ)) ^ 2 *
        (A * (((k:ℝ)+1)*(4*(n:ℝ)+6)) * growth A n k ^ 2)) := by gcongr
    _ = _ := by
      rw [Nat.factorial_succ,pow_succ]
      push_cast
      field_simp
      ring

private theorem major_summable {A : ℝ} (hA : 0 ≤ A) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Summable (major A n r) := by
  apply summable_of_ratio_norm_eventually_le (show (1/2:ℝ) < 1 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4 * r^2 * A * (4*(n:ℝ)+6)))] with k hk
  rw [Real.norm_of_nonneg (major_nonneg _ _ hr _),Real.norm_of_nonneg (major_nonneg _ _ hr _)]
  apply (sq_le_sq₀ (major_nonneg _ _ hr _) (mul_nonneg (by norm_num) (major_nonneg _ _ hr _))).mp
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+1 by positivity)
  refine (major_step hA n r k).trans ?_
  have h := mul_le_mul_of_nonneg_right hk (sq_nonneg (major A n r k))
  nlinarith only [h,sq_nonneg (major A n r k)]

theorem growth_sum (A : ℝ) (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    Summable (fun k => r^k / (k.factorial : ℝ) * growth A n k) := by
  refine Summable.of_nonneg_of_le (fun k => major_nonneg A n hr k) (fun k => ?_)
    (major_summable (abs_nonneg A) n hr)
  exact mul_le_mul_of_nonneg_left (growth_mono (le_abs_self A) n k) (by positivity)

variable (ha : Summable (fun k => ‖a k‖^2)) (h0 : ∀ i, a (0,i) = 0)

theorem power_below (hx : Below n x) (k : ℕ) :
    Below (n+k) ((radiation a ha h0 ^ k) x) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,← Nat.add_assoc]
    exact radiation_below ha h0 ih

theorem power_norm (hx : Below n x) (k : ℕ) :
    ‖embed ((radiation a ha h0 ^ k) x)‖ ≤ growth (mass a) n k * ‖embed x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,growth_succ,mul_assoc]
    refine (radiation_norm ha h0 (power_below ha h0 hx k)).trans ?_
    rw [Nat.cast_add]
    exact mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _)

/-- The radius is infinite, even on core inputs with infinitely many occupied labels. -/
theorem entire (z : ℂ) (x : Core) :
    Summable (fun k => ‖coefficient z k • embed ((radiation a ha h0 ^ k) x)‖) := by
  obtain ⟨n,hx⟩ := has_cap x
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    ((growth_sum (mass a) n ‖z‖ (norm_nonneg _)).mul_right ‖embed x‖)
  rw [norm_smul,coefficient_norm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (power_norm ha h0 hx k) (by positivity)

#print axioms growth_sum
#print axioms power_below
#print axioms power_norm
#print axioms entire

end ADM.Slice.Tidal.Fock.Pulse
