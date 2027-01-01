import SliceWeylBareControl

/-! # Probability of ending in few occupied modes under the actual clock -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Bare
open Set Filter ADM.Quantum
open ADM.Quantum.TorusAtlas (Atlas)
open ADM.Quantum.TorusAtlas.Clip (Window)
open ADM.Quantum.LatticeCharge (Site)
open ADM.Quantum.Osgood (siteFreq siteFreq_pos clockU atPlanck)
open ADM.Quantum.Osgood.Pair
open ADM.Quantum.Osgood.Pair.Sample (Hilbert)
open ADM.Quantum.Osgood.Pair.Escape (few bounded project project_le project_apply
  project_inner project_idem project_mono mass_sum source source_mass sparse_test)
open ADM.Quantum.AntiWick.Infinite (AllMode AllOcc)
open ADM.Quantum.AntiWick.Infinite.Occupation (ParticleCap ModeBound TotalBound)
open scoped Topology InnerProductSpace ComplexConjugate Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
variable {x y : Hilbert} {s c a h t δ ε B M b r : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {n N L R : ℕ} {i : Site} {S : Finset Site}


theorem sparse (N : ℕ) (hx : ‖x‖ = 1) (hb : 0 ≤ b)
    (hf : ∀ i ∈ cube n, b ≤ ‖v (gain s c i) t‖) :
    (n:ℝ)^15 * (b * ‖project (few N) x‖)^2 ≤
      2 * debt n s c t x + 2 * ((N:ℝ)+2) := by
  have he (i : Site) (hi : i ∈ cube n) :
      (b * ‖project (few N) x‖)^2 ≤
        2 * ‖down i n x - v (gain s c i) t • x‖^2 +
        2 * ‖project (source N i) x‖^2 := by
    have h := (mul_le_mul_of_nonneg_right (hf i hi) (norm_nonneg _)).trans
      (sparse_test N i n x (v (gain s c i) t))
    refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
    linarith only [sq_nonneg (‖down i n x - v (gain s c i) t • x‖ -
      ‖project (source N i) x‖)]
  have h := Finset.sum_le_sum he
  rw [Finset.sum_const,nsmul_eq_mul,cube_card,Nat.cast_pow,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum] at h
  have hm := source_mass N (cube n) x
  rw [hx,one_pow,mul_one] at hm
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by norm_num)))

/-- The input budget is a mean number. The output cutoff is the number of
distinct occupied modes, allowing unrestricted occupation in each. -/
theorem count (w : Window u a) (ρ : TorusQuantum.Width) (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ x : Hilbert, ‖x‖ = 1 →
      ∀ B : ℝ, TotalBound x.val B → ∀ N : ℕ,
        (level h:ℝ)^15 *
          (min (Escape.floor a δ) 1 * ‖project (few N) (run β ρ w x h t)‖)^2 ≤
            8*B + 2*(N:ℝ) + 5 := by
  have hp := Escape.floor_pos a hd
  filter_upwards [transported w ρ,level_limit.eventually (cube_squeeze s u.branch a hd)]
    with h he hf β hm t ht ha x hx B hb N
  have hu := (run_norm β ρ w x h t).trans hx
  by_cases hB : B ≤ (level h:ℝ)^15
  · have hi : ∀ i, ModeBound x.val i ((level h:ℝ)^15) :=
      fun i S => (hb.mode i S).trans hB
    have hg := (he β hm x hx hi t ha).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (defects _ hx hb) (by norm_num)))
    have hh := sparse N hu (le_min hp.le zero_le_one)
      (fun i hi => (min_le_left _ _).trans (hf i hi t ht ha))
    linarith only [hh,hg]
  · have hl := mul_le_one₀ (min_le_right (Escape.floor a δ) 1) (norm_nonneg _)
      ((project_le (few N) _).trans_eq hu)
    refine (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) hl)).trans ?_
    linarith only [not_le.mp hB,show (0:ℝ) ≤ (level h:ℝ)^15 by positivity,
      Nat.cast_nonneg (α:=ℝ) N]

def rate (a δ : ℝ) : ℝ := (min (Escape.floor a δ) 1)^2 / 8192^3

theorem rate_pos (a : ℝ) (hd : 0 < δ) : 0 < rate a δ := by
  have hp := Escape.floor_pos a hd
  unfold rate
  positivity

theorem size_bound (hh : 0 < h) (hu : h ≤ 1) (hn : 1 ≤ level h) :
    Real.log (1/h)^3 ≤ (8192:ℝ)^3 * (level h:ℝ)^15 := by
  have h₁ : (1:ℝ) ≤ level h := by exact_mod_cast hn
  have hx : (level h:ℝ)+1 ≤ 2 * level h := by linarith only [h₁]
  have hlog := level_range hh hu
  have hb : Real.log (1/h) ≤ 8192 * (level h:ℝ)^5 := by
    linarith only [hlog.2,pow_le_pow_left₀ (by positivity) hx 5]
  have hz : 0 ≤ Real.log (1/h) := (by positivity : 0 ≤ 256*(level h:ℝ)^5).trans hlog.1
  exact (pow_le_pow_left₀ hz hb 3).trans_eq (by ring)

/-- Uniform quantitative three-dimensional lower bound. No frequency
restriction on either input particles or retained output particles. -/
theorem price (w : Window u a) (ρ : TorusQuantum.Width) (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ x : Hilbert, ‖x‖ = 1 →
      ∀ B : ℝ, TotalBound x.val B → ∀ N : ℕ,
        rate a δ * Real.log (1/h)^3 * ‖project (few N) (run β ρ w x h t)‖^2 ≤
          8*B + 2*(N:ℝ) + 5 := by
  filter_upwards [count w ρ hd,Ioc_mem_nhdsGT zero_lt_one,
    level_limit.eventually (eventually_ge_atTop 1)]
    with h hc hh hn β hm t ht ha x hx B hb N
  have hp := (rate_pos a hd).le
  refine le_trans ?_ (hc β hm t ht ha x hx B hb N)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (size_bound hh.1 hh.2 hn) hp) (sq_nonneg _)).trans_eq ?_
  unfold rate
  ring

#print axioms sparse
#print axioms count
#print axioms price
end ADM.Slice.Tidal.Fock.Bare
