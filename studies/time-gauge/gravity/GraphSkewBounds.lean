import GraphSkewRays

/-! # Small values and a nonvanishing averaged antisymmetric response -/
noncomputable section
namespace ADM.GraphKinematics.Skew
open Filter MeasureTheory Finset
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 850000
set_option maxRecDepth 2400

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    {s : Positions D (Lp ℂ 2 μ)} {d : D → Lp ℂ 2 μ}
    {P : Mode.Sector s d} {z a b c e : Ω → ℕ → ℂ}

namespace Rays
variable (w : Rays P z a b c e)

theorem point_size (p : D) (m : ℕ) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, ‖s.J (p*w.test m n) x‖ ≤ (n:ℝ)⁻¹ * (‖P.ev x p‖ * w.B x ^ 2) := by
  filter_upwards [w.bound,ae_all_iff.mpr fun n => P.value (p*w.test m n)] with x h h₀
  intro n
  have hh := Curvature.offset_bound (u:=fun k => P.ev x (w.pos k)) m 6 (fun i => (h i).2.1) n
  have he : P.ev x (w.test m n) = (↑((n:ℝ)⁻¹):ℂ) *
      (((n:ℂ)^6 * P.ev x (w.neg n)) * ((n:ℂ)^6 * P.ev x (w.pos (n+m)))) := by
    rw [test,map_smul,map_mul,smul_eq_mul]
    by_cases hn : n = 0
    · simp [hn]
    have hm : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    rw [Complex.ofReal_inv,Complex.ofReal_natCast]
    field_simp
  rw [h₀,map_mul,he,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),norm_mul,mul_left_comm,pow_two]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul (h n).1 hh (norm_nonneg _) ((norm_nonneg _).trans (h n).1))
    (norm_nonneg _)) (by positivity)

theorem size (p : D) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖s.J (p*w.test m n)‖ ≤ (n:ℝ)⁻¹ * B := by
  let U := (w.finite p).toLp _
  refine ⟨‖U‖,norm_nonneg _,fun n => ?_⟩
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [w.point_size p m,(w.finite p).coeFn_toLp] with x h he
  rw [show U x = _ from he,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact h n

theorem small (p : D) (m : ℕ) :
    Tendsto (fun n => s.J (p*w.test m n)) atTop (𝓝 0) := by
  obtain ⟨B,_,hb⟩ := w.size p m
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  exact squeeze_zero_norm hb (by simpa using ht.mul_const B)

theorem bound_d (m n : ℕ) :
    ∀ᵐ x ∂μ, ‖d (w.test m n) x‖ ≤ w.B x ^ 2 + w.B x ^ 2 := by
  filter_upwards [w.bound,P.variation (w.test m n)] with x h he
  have hp := (norm_nonneg _).trans (h n).1
  rw [he,w.derivative,pow_two]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul ((n:ℂ)^6 * P.ev x (w.neg n))]
  exact add_le_add
    (mul_le_mul (h n).2.2.1 (Curvature.offset_bound (u:=fun k => P.ev x (w.pos k)) m 6 (fun i => (h i).2.1) n) (norm_nonneg _) hp)
    (mul_le_mul (h n).1 (Curvature.offset_bound (u:=fun k => P.der x (w.pos k)) m 5 (fun i => (h i).2.2.2) n) (norm_nonneg _) hp)

theorem detected {m : ℕ}
    (hn : ¬∀ᵐ x ∂μ, Marker.atoms (response (a x) (b x) (c x) (e x)) (z x) m = 0) :
    ∃ y : Lp ℂ 2 μ, y ≠ 0 ∧
      Tendsto (Mode.average (fun n => d (w.test m n))) atTop (𝓝 y) := by
  let u (n : ℕ) := d (w.test m n)
  have ht : MemLp (fun x => w.B x ^ 2) 2 μ := by simpa using w.finite 1
  have ha := ae_all_iff.mpr (Mode.average_ae u)
  have hb (n : ℕ) : ∀ᵐ x ∂μ, ‖Mode.average u n x‖ ≤ w.B x ^ 2 + w.B x ^ 2 := by
    filter_upwards [ha,ae_all_iff.mpr (w.bound_d m)] with x he h
    rw [he]
    exact Marker.mean_bound (by positivity) h n
  have hc : ∀ᵐ x ∂μ, Tendsto (fun n => Mode.average u n x) atTop
      (𝓝 (Marker.atoms (response (a x) (b x) (c x) (e x)) (z x) m)) := by
    filter_upwards [ha,w.limit m] with x he h
    exact h.congr' (Eventually.of_forall fun n => (he n).symm)
  obtain ⟨y,he,hy⟩ := Mode.dominated (ht.add ht) hb hc
  refine ⟨y,?_,hy⟩
  rintro rfl
  apply hn
  filter_upwards [he,Lp.coeFn_zero ℂ 2 μ] with x h he'
  exact h.symm.trans he'

end Rays

#print axioms Rays.point_size
#print axioms Rays.size
#print axioms Rays.small
#print axioms Rays.bound_d
#print axioms Rays.detected

end ADM.GraphKinematics.Skew
