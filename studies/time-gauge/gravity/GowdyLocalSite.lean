import GowdyLocalSiteAngle

/-! # Local area recovery with unknown positive amplitude

Only three squared signals of one fixed harmonic enter the result.
The interval is independent of amplitude and includes a prescribed
center, which can also be the launch time. -/

noncomputable section
namespace ADM.Gowdy.LocalSite
open Weyl (Time)
open Single Set
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2400


private theorem parallel {a b A B : ℝ} (ha : a ^ 2 = A ^ 2) (hb : b ^ 2 = B ^ 2)
    (hs : (a + b)^2 = (A + B)^2) : a * B - b * A = 0 := by
  have hp : a * b = A * B := by linarith only [ha,hb,hs]
  apply sq_eq_zero_iff.mp
  linear_combination B ^ 2 * ha + A ^ 2 * hb - 2 * A * B * hp

theorem signals_parallel {i : ℕ} {z w : Point} {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (h : ∀ r ∈ axes, (ρ * signal i r z)^2 = (σ * signal i r w)^2) :
    cross i (areas z) (areas w) = 0 := by
  have hd := h (1,0) (by simp [axes])
  have hb := h (0,1) (by simp [axes])
  have hs := h (1,1) (by simp [axes])
  simp only [signal,readout,zero_mul,one_mul,add_zero,zero_add,mul_add] at hd hb hs
  have e := parallel hd hb hs
  apply mul_left_cancel₀ (mul_pos hρ hσ).ne'
  rw [cross,trans_areas,trans_areas]
  linear_combination e

theorem amplitude_eq {i : ℕ} {z : Point} {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (h : ∀ r ∈ axes, (ρ * signal i r z)^2 = (σ * signal i r z)^2) : ρ = σ := by
  have hm : ∃ r ∈ axes, signal i r z ≠ 0 := by
    rcases column_nonzero i (areas_pos z) with hb|hd
    · refine ⟨(0,1),by simp [axes],?_⟩
      simpa only [signal,readout,zero_mul,one_mul,zero_add,trans_areas] using hb
    refine ⟨(1,0),by simp [axes],?_⟩
    simpa only [signal,readout,zero_mul,one_mul,add_zero,trans_areas] using hd
  obtain ⟨r,hr,hn⟩ := hm
  have he := h r hr
  rw [mul_pow,mul_pow] at he
  exact (sq_eq_sq₀ hρ.le hσ.le).mp (mul_right_cancel₀ (pow_ne_zero 2 hn) he)

/-- Three squared quadratures at one harmonic identify both the observation
area and the positive amplitude. The launch area is known and fixed. -/
theorem interval (i : ℕ) (s T : Time) :
    ∃ a b : Time, a < T ∧ T < b ∧
      ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, ∀ ρ σ : ℝ, 0 < ρ → 0 < σ →
        (∀ r ∈ axes, (ρ * signal i r (s,t))^2 = (σ * signal i r (s,u))^2) →
        ρ = σ ∧ t = u := by
  obtain ⟨a,b,ha,hb,hsep⟩ := phase_interval i s T
  refine ⟨a,b,ha,hb,?_⟩
  intro t ht u hu ρ σ hρ hσ he
  have e := hsep t ht u hu (signals_parallel hρ hσ he)
  subst u
  exact ⟨amplitude_eq hρ hσ he,rfl⟩

#print axioms signals_parallel
#print axioms amplitude_eq
#print axioms interval

end ADM.Gowdy.LocalSite
