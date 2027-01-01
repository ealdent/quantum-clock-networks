import MellinBoundaryBase

/-! # Two scalar samples determine the boundary coefficients

These samples evaluate a polynomial function of real scalar data.
They are not proposed as point measurements on a continuum Hilbert space. -/
noncomputable section
namespace ADM.Quantum.Response.Mellin
open TorusSpace Wheeler HJ Retarded
open HalfFock (embed P)
open HalfFock.Oscillator (amp)
open HalfFock.Oscillator.Profile (excited state_norm excited_norm)
open ShapeTime (Regular reference)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000

variable {m c : ℝ} {z : Q}

open Filter
open scoped Topology

theorem boundary_zero (hm : 0 < m) (hc : c ≠ 0) (hz : Regular z) (b d : ℂ) :
    boundary m c b d z 0 = b := by
  rw [boundary,value_full hm hc hz,level_field _ _ hz]
  change b + d * ((amp m : ℂ) *
    (HalfFock.B _ 0 + Complex.I * HalfFock.B _ 0)) / _ = b
  simp [HalfFock.B]

/-- One nonzero scalar sample works simultaneously for every preparation
of the two coefficients. The second sample is the zero scalar. -/
theorem boundary_samples (hm : 0 < m) (hc : c ≠ 0) (hz : Regular z) :
    ∃ h : R, ∃ u : ℂ, u ≠ 0 ∧ ∀ b d : ℂ, boundary m c b d z 0 = b ∧
      (boundary m c b d z h - boundary m c b d z 0) / u = d := by
  obtain ⟨φ,hφ⟩ := value_nonzero hm hc hz
  refine ⟨coordinate m (fixed z φ),value m (rateH c) (fixed z φ) / (normalization m z : ℂ),
    div_ne_zero hφ (Complex.ofReal_ne_zero.mpr (normalization_pos hm hz).ne'),fun b d => ?_⟩
  have he : value m (rateH c) (fixed z (amp m • (nu z * coordinate m (fixed z φ)))) =
      value m (rateH c) (fixed z φ) := by
    rw [value_full hm hc hz,value_level hm hc (fixed_regular hz φ),fixed_level]
  rw [boundary_zero hm hc hz]
  refine ⟨rfl,?_⟩
  rw [boundary,he,add_sub_cancel_left,mul_div_assoc,
    mul_div_cancel_right₀ _ (div_ne_zero hφ (Complex.ofReal_ne_zero.mpr
      (normalization_pos hm hz).ne'))]

theorem boundary_injective (hm : 0 < m) (hc : c ≠ 0) (hz : Regular z) :
    Function.Injective (fun a : ℂ × ℂ => boundary m c a.1 a.2 z) := by
  obtain ⟨h,u,_,e⟩ := boundary_samples hm hc hz
  rintro ⟨b,d⟩ ⟨b',d'⟩ (a : boundary m c b d z = boundary m c b' d' z)
  have p := e b d
  rw [a] at p
  exact Prod.ext (p.1.symm.trans (e b' d').1) (p.2.symm.trans (e b' d').2)

theorem boundary_nonconstant (hm : 0 < m) (hc : c ≠ 0) (hz : Regular z)
    (b : ℂ) {d : ℂ} (hd : d ≠ 0) :
    ∃ h : R, boundary m c b d z h ≠ boundary m c b d z 0 := by
  obtain ⟨h,u,_,e⟩ := boundary_samples hm hc hz
  refine ⟨h,fun h₀ => hd ?_⟩
  rw [←(e b d).2,h₀,sub_self,zero_div]

variable {ι : Type*} {l : Filter ι} {B D : ι → ℂ}

theorem boundary_tendsto {b d : ℂ} (hb : Tendsto B l (𝓝 b)) (hd : Tendsto D l (𝓝 d))
    (m c : ℝ) (z : Q) (h : R) :
    Tendsto (fun i => boundary m c (B i) (D i) z h) l (𝓝 (boundary m c b d z h)) :=
  hb.add ((hd.mul_const _).div_const _)

/-- Pointwise limits of these two-coefficient sections are still in the
same sector. Convergence of the two scalar samples determines both limits. -/
theorem boundary_limit [l.NeBot] (hm : 0 < m) (hc : c ≠ 0) (hz : Regular z)
    {g : R → ℂ} (hf : ∀ h, Tendsto (fun i => boundary m c (B i) (D i) z h) l (𝓝 (g h))) :
    ∃ b d : ℂ, Tendsto B l (𝓝 b) ∧ Tendsto D l (𝓝 d) ∧ g = boundary m c b d z := by
  obtain ⟨h,u,_,e⟩ := boundary_samples hm hc hz
  have hb : Tendsto B l (𝓝 (g 0)) := by
    simpa only [boundary_zero hm hc hz] using hf 0
  have hd : Tendsto D l (𝓝 ((g h - g 0)/u)) :=
    (((hf h).sub (hf 0)).div_const u).congr' (Eventually.of_forall fun i => (e (B i) (D i)).2)
  exact ⟨_,_,hb,hd,funext fun x => tendsto_nhds_unique (hf x) (boundary_tendsto hb hd m c z x)⟩

#print axioms boundary_samples
#print axioms boundary_injective
#print axioms boundary_nonconstant
#print axioms boundary_limit
end ADM.Quantum.Response.Mellin
