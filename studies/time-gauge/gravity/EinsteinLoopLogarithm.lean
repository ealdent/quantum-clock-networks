import EinsteinLoopFloor

/-! # Logarithmic divergence at every sufficiently large radial cutoff -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Loop
open Filter Set Flow RadialTT Flow.DeSitter Flow.DeSitter.Torus
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Window
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096


variable {F : Triad → ℝ}

private theorem linear_growth {u : ℕ → ℝ} {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (h : ∀ᶠ n : ℕ in atTop, A ≤ u (n+1)-u n ∧ u (n+1)-u n ≤ B) :
    ∀ᶠ n : ℕ in atTop, (A/2)*n ≤ u n ∧ u n ≤ (2*B)*n := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 h
  have hh (m : ℕ) (hm : n ≤ m) :
      A * m + (u n - A*n) ≤ u m ∧ u m ≤ B * m + (u n - B*n) := by
    induction m,hm using Nat.le_induction with
    | base => exact ⟨by linarith,by linarith⟩
    | succ m hm ih =>
      obtain ⟨hl,hr⟩ := hn m hm
      push_cast
      exact ⟨by linarith [ih.1],by linarith [ih.2]⟩
  filter_upwards [eventually_ge_atTop n,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((A*n-u n)/(A/2))),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((u n-B*n)/B))]
    with m hm low high
  have hlow := (div_le_iff₀ (half_pos ha)).mp low
  have hhigh := (div_le_iff₀ hb).mp high
  obtain ⟨h₁,h₂⟩ := hh m hm
  exact ⟨by linarith,by linarith⟩

def Logarithmic (u : ℕ → ℝ) : Prop :=
  ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ᶠ N : ℕ in atTop,
    L * Real.log N ≤ u N ∧ u N ≤ U * Real.log N

theorem Critical.logarithmic (h : Critical F) (e : Catalog) :
    Logarithmic (radial e F) := by
  obtain ⟨A,B,ha,hb,he⟩ := h.increment e
  have ht : Tendsto (fun n : ℕ => (8:ℕ)^n) atTop atTop :=
    Nat.tendsto_pow_atTop_atTop_of_one_lt (show 1 < (8:ℕ) by decide)
  have hh := linear_growth (u := fun n => radial e F (8^n)) ha hb (by
    filter_upwards [ht.eventually he] with n hn
    rw [pow_succ' (8:ℕ)]
    exact hn)
  have hm := ht.eventually (h.radial_mono e)
  obtain ⟨n₀,hn⟩ := eventually_atTop.1 ((hh.and hm).and (eventually_ge_atTop 1))
  have hlog := Real.log_pos (show (1:ℝ)<8 by norm_num)
  refine ⟨A/(4*Real.log 8),4*B/Real.log 8,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (8^n₀),h.radial_mono e,eventually_ge_atTop 1]
    with N hN hmono hN'
  obtain ⟨n,hx,hy⟩ := exists_nat_pow_near hN' (show (1:ℕ)<8 by norm_num)
  have hnn : n₀ ≤ n := by
    by_contra! hz
    exact hy.not_ge ((Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hz)).trans hN)
  obtain ⟨⟨hl,hs⟩,hp⟩ := hn n hnn
  have hu := (hn (n+1) (by omega)).1.1.2
  have l := hl.1.trans (hs N hx)
  have r := (hmono _ hy.le).trans hu
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hp
  have l' : Real.log ((8:ℝ)^n) ≤ Real.log N :=
    Real.log_le_log (by positivity) (by exact_mod_cast hx)
  have r' : Real.log N ≤ Real.log ((8:ℝ)^(n+1)) :=
    Real.log_le_log (by exact_mod_cast (show 0 < N from hN')) (by exact_mod_cast hy.le)
  rw [Real.log_pow] at l' r'
  push_cast at r r'
  constructor
  · refine le_trans ?_ l
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hz : Real.log N ≤ 2 * n * Real.log 8 := r'.trans
      (mul_le_mul_of_nonneg_right (by linarith) hlog.le)
    linarith only [mul_le_mul_of_nonneg_left hz ha.le]
  · refine le_trans r ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hlog]
    have hz : (n+1:ℝ) * Real.log 8 ≤ 2 * Real.log N := by
      linarith only [l',mul_le_mul_of_nonneg_right hn' hlog.le]
    linarith only [mul_le_mul_of_nonneg_left hz hb.le]

#print axioms Critical.logarithmic
end ADM.Quantum.HJ.TensorCubic.Loop
