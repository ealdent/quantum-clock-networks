import TorusSharpDensityBase
import GowdyWeylDensity

/-! # Completeness of the Gaussian kets in the position representation -/
noncomputable section
namespace ADM.Quantum.Sharp
open MeasureTheory AntiWick
open scoped Topology Real InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {f : ℝ → ℝ} {C : ℝ}

open ADM.Gowdy.Weyl (phase phase_star fourier_zero)

theorem ket_modulation (p x : ℝ) : ket ((p:ℂ) * Complex.I) x = phase (p*x) * (gauss x : ℂ) := by
  have hn : ‖(p:ℂ) * Complex.I‖^2 = p^2 := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [ket,hn,Complex.ofReal_exp,mul_assoc,← Complex.exp_add,
    Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_ofNat,
    mul_pow (p:ℂ) Complex.I 2,Complex.I_sq,phase,Complex.ofReal_mul]
  rw [show -((p:ℂ)^2)/2 + (p*Complex.I*x - ((p:ℂ)^2 * -1)/2) = p*(x:ℂ)*Complex.I by ring]
  exact mul_comm _ _

/-- An orthogonality test using only the imaginary line of labels. -/
theorem wave_orthogonal (v : Lp ℂ 2 (volume : Measure ℝ))
    (h : ∀ p : ℝ, ⟪wave ((p:ℂ) * Complex.I),v⟫_ℂ = 0) : v = 0 := by
  have hz (p : ℝ) : (∫ x, phase (p*x) * ⟪wave 0 x,v x⟫_ℂ) = 0 := by
    refine Eq.trans ?_ (h (-p))
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [wave_ae 0,wave_ae ((↑(-p):ℂ) * Complex.I)] with x hx hy
    rw [hx,hy,ket_zero,ket_modulation,RCLike.inner_apply',RCLike.inner_apply']
    change _ = star (_ * _) * _
    rw [star_mul,phase_star,neg_mul,neg_neg,mul_comm (star (gauss x:ℂ)),mul_assoc]
    rfl
  have hzero := fourier_zero (L2.integrable_inner (wave 0) v) hz
  apply Lp.ext
  filter_upwards [hzero,wave_ae 0,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx hw h0
  rw [RCLike.inner_apply',hw,ket_zero] at hx
  rw [h0]
  exact (mul_eq_zero.mp hx).resolve_left (by simpa using (gauss_pos x).ne')

theorem ket_total_imaginary :
    Dense ((Submodule.span ℂ (Set.range (fun p : ℝ => wave ((p:ℂ) * Complex.I))) :
      Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))) : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  let K := Submodule.span ℂ (Set.range (fun p : ℝ => wave ((p:ℂ) * Complex.I)))
  have ho : Kᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    rw [Submodule.mem_bot]
    exact wave_orthogonal v fun p => (K.mem_orthogonal v).mp hv _ (Submodule.subset_span ⟨p,rfl⟩)
  intro x
  change x ∈ closure (K : Set (Lp ℂ 2 (volume : Measure ℝ)))
  rw [← Submodule.topologicalClosure_coe,← K.orthogonal_orthogonal_eq_closure,ho,
    Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

theorem ket_total : Dense ((Submodule.span ℂ (Set.range wave) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))) : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  apply ket_total_imaginary.mono
  exact Submodule.span_mono (by rintro _ ⟨p,rfl⟩; exact ⟨_,rfl⟩)

#print axioms ket_modulation
#print axioms wave_orthogonal
#print axioms ket_total_imaginary
#print axioms ket_total

end ADM.Quantum.Sharp
