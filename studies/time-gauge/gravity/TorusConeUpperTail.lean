import TorusConeUpperDual

/-! # Uniform high-free-energy tails in the three-wave sector -/
noncomputable section
namespace ADM.Quantum.TorusCone.Upper
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open LatticeTT (freq TT tensor pol projectTT)
open TensorForm (Ray Forward forward_ne)
open ScaleTT (waveTrace waveMomentum)
open LatticeReduced (kineticCubic curvatureCubic dual stiffness)
open EinsteinVertex (vertex angular k₁ k₂ k₃ A₁ A₂ A₃ tt₁ tt₂ tt₃)
open scoped Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000

open TorusQuantum (Occ wave wave_card pure_wave global_sector model momentum momentum_zero Width)
open TorusForm (Block neutral_mem energy energy_ge column power power_pos mass)
open LatticeChart (Coord unitCoord Input Inside field field_scale)
open ScaleTT (WidthBound)
open HJ.TensorCubic.Window (pol_bound)
variable {S : Finset Site} {c s r : ℝ} {J : ℕ}

open ScaleTT (Mode Frame)
open Bargmann (weight weight_pos)

open HJ.TensorCubic.Shell (pairBound pair_sum)
open HJ.Flow.DeSitter.Torus (siteK siteK_pos)
variable {p : ℝ}

open TorusForm (sq read)
variable {T δ : ℝ}

theorem sq_tail (hT : 0 < T) (hδ : 0 < δ) (x : Block S J → ℂ)
    (hx : ∀ μ, x μ ≠ 0 → T ≤ energy μ.val) :
    sq (power (p-2*δ)) x ≤ (T^(-δ))^2 * sq (power p) x := by
  rw [TorusForm.sq,TorusForm.sq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro μ _
  by_cases hm : x μ = 0
  · simp [hm]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hμ := zero_lt_one.trans_le (energy_ge μ.val)
  rw [power,power,show p-2*δ = (-δ + -δ) + p by ring,
    Real.rpow_add hμ,Real.rpow_add hμ,← pow_two]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (Real.rpow_le_rpow_of_nonpos hT (hx _ hm) (neg_nonpos.mpr hδ.le)) _) (by positivity)

/-- Any power smaller than half the excess over seven gives uniform decay. -/
theorem tail (r d : ℝ) (hd : 0 < d) (hδ : 0 < δ) (hp : 7+2*δ < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Finset Site} {J : ℕ} (b : Frame), b.unit = d → Matched b r S →
    ∀ (ρ : Width) {c : ℝ} (hc : c ≠ 0) {T : ℝ}, 0 < T → ∀ (x : Block S J → ℂ),
    (∀ μ, x μ ≠ 0 → Pure μ.val ∧ T ≤ energy μ.val) →
    ‖read (column b ρ hc r) x‖ ≤ C * T^(-δ) * Real.sqrt (sq (power p) x) := by
  obtain ⟨C,hC,h⟩ := bounded r d hd (p:=p-2*δ) (by linarith)
  refine ⟨C,hC,?_⟩
  intro S J b hb hw ρ c hc T hT x hx
  refine (h b hb hw ρ hc x (fun μ hμ => (hx μ hμ).1)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have hh := Real.sqrt_le_sqrt (sq_tail (p:=p) hT hδ x (fun μ hμ => (hx μ hμ).2))
  rwa [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0 ≤ T^(-δ))] at hh

theorem uniform_tail (r d : ℝ) (hd : 0 < d) (hp : 7 < p) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ {S : Finset Site} {J : ℕ} (b : Frame), b.unit = d → Matched b r S →
    ∀ (ρ : Width) {c : ℝ} (hc : c ≠ 0) (x : Block S J → ℂ),
    (∀ μ, x μ ≠ 0 → Pure μ.val ∧ T ≤ energy μ.val) →
    ‖read (column b ρ hc r) x‖ ≤ ε * Real.sqrt (sq (power p) x) := by
  have hδ : 0 < (p-7)/4 := by linarith
  obtain ⟨C,_,h⟩ := tail r d hd hδ (p:=p) (by linarith)
  have hl : Tendsto (fun T : ℝ => C * T^(-((p-7)/4))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hδ).const_mul C
  filter_upwards [eventually_gt_atTop 0,hl.eventually (gt_mem_nhds he)] with T hT hh
  intro S J b hb hw ρ c hc x hx
  exact (h b hb hw ρ hc hT x hx).trans (mul_le_mul_of_nonneg_right hh.le (Real.sqrt_nonneg _))

#print axioms tail
#print axioms uniform_tail

end ADM.Quantum.TorusCone.Upper
