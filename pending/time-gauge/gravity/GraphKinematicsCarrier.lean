import GraphKinematicsSideband

/-! # Quadratic position probes from normalized linear modes -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

namespace Mode
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {D : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    {s : Positions D (Lp ℂ 2 μ)} {q : Tensor D} {W : s.Potential} {H : s.Operator}
    {x : Lp ℂ 2 μ} {d : D → Lp ℂ 2 μ}

/-- Pointwise multiplication and one directional derivative on the position algebra. -/
structure Sector (s : Positions D (Lp ℂ 2 μ)) (d : D → Lp ℂ 2 μ) where
  ev : Ω → D →ₐ[ℂ] ℂ
  der : Ω → D →ₗ[ℂ] ℂ
  mul : ∀ x a b, der x (a*b) = der x a * ev x b + ev x a * der x b
  value : ∀ a, ∀ᵐ x ∂μ, s.J a x = ev x a
  variation : ∀ a, ∀ᵐ x ∂μ, d a x = der x a

def dropTwo (n : ℕ) : ℝ := ((n:ℝ)⁻¹)^2

theorem dropTwo_le (n : ℕ) : dropTwo n ≤ 1 := by
  cases n with
  | zero => simp [dropTwo]
  | succ n =>
    have hp : 1 ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp)

theorem dropTwo_zero : Tendsto dropTwo atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  unfold dropTwo
  simpa using ht.pow 2

/-- In the metric example, A and C are n⁶ times the modes at -nk and
(n+m)k, respectively. They belong to D individually. Their derivatives
are measured in the n⁴ normalization. -/
structure Carrier (P : Sector s d) (z a b : Ω → ℕ → ℂ) (m : ℕ) where
  A : ℕ → D
  C : ℕ → D
  B : Ω → ℝ
  finite : ∀ p, MemLp (fun x => ‖P.ev x p‖ * B x ^ 2) 2 μ
  bound : ∀ᵐ x ∂μ, ∀ n, ‖P.ev x (A n)‖ ≤ B x ∧ ‖P.ev x (C n)‖ ≤ B x ∧
    ‖(dropTwo n:ℂ) * P.der x (A n)‖ ≤ B x ∧ ‖(dropTwo n:ℂ) * P.der x (C n)‖ ≤ B x
  modes : ∀ᵐ x ∂μ, Marker.Sideband m (z x) (a x) (b x)
    (fun n => P.ev x (A n)) (fun n => (dropTwo n:ℂ) * P.der x (A n))
    (fun n => P.ev x (C n)) (fun n => (dropTwo n:ℂ) * P.der x (C n))

namespace Carrier
variable {P : Sector s d} {z a b : Ω → ℕ → ℂ} {m : ℕ} (c : Carrier P z a b m)

def test (n : ℕ) : D := (dropTwo n:ℂ) • (c.A n * c.C n)

theorem deriv (x : Ω) (n : ℕ) : P.der x (c.test n) =
    ((dropTwo n:ℂ) * P.der x (c.A n)) * P.ev x (c.C n) +
      P.ev x (c.A n) * ((dropTwo n:ℂ) * P.der x (c.C n)) := by
  rw [test,map_smul,smul_eq_mul,P.mul]
  ring

theorem value_le (p : D) :
    ∀ᵐ x ∂μ, ∀ n, ‖s.J (p*c.test n) x‖ ≤ dropTwo n * (‖P.ev x p‖ * c.B x ^ 2) := by
  filter_upwards [c.bound,ae_all_iff.mpr fun n => P.value (p*c.test n)] with x h h₀
  intro n
  have hp : 0 ≤ dropTwo n := by unfold dropTwo; positivity
  rw [h₀,map_mul,test,map_smul,map_mul,norm_mul,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hp,norm_mul,mul_left_comm,pow_two]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul (h n).1 (h n).2.1 (norm_nonneg _) ((norm_nonneg _).trans (h n).1))
    (norm_nonneg _)) hp

theorem vanishes (p : D) :
    Tendsto (fun n => s.J (p*c.test n)) atTop (𝓝 0) := by
  apply small (c.finite p)
  · intro n
    filter_upwards [c.value_le p] with x h
    exact (h n).trans (mul_le_of_le_one_left (by positivity) (dropTwo_le n))
  filter_upwards [c.value_le p] with x h
  exact squeeze_zero_norm h (by simpa using dropTwo_zero.mul_const (‖P.ev x p‖ * c.B x ^ 2))

end Carrier
end Mode
#print axioms Mode.Carrier.deriv
#print axioms Mode.Carrier.vanishes
end ADM.GraphKinematics
