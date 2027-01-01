import TorusQuadraticMomentLimitEstimate

/-! # Strong convergence of the ladders, allowing the input vector to vary -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Real (exp)
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c r t : ℝ} {A : Finset Site}
  {x y : Space} {n N d : ℕ} {μ : AllOcc}

open AntiWick.Infinite.Occupation (raised raised_sq)
variable {C D : ℝ} {xN yN : ℕ → Space}

private theorem ladder_cauchy (L : ℕ → Space →L[ℂ] Space)
    (hp : ∀ N x, ‖L N x‖^2 ≤ ‖x‖ * ‖W N x‖)
    (hs : ∀ {n N : ℕ} {v : Space}, n ≤ N → ParticleCap v n → L N v = L n v)
    (hb : ∀ N : ℕ, ‖W N y‖ ≤ C) : CauchySeq (fun N => L N y) := by
  have hc := (norm_nonneg _).trans (hb 0)
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (C^2 / (ε/2)^2)
  have hk' := (div_lt_iff₀' (by positivity : 0 < (ε/2)^2)).mp hk
  have hnear (N : ℕ) (hN : k ≤ N) :
      dist (L N y) (L k (y - numberTail k y)) < ε/2 := by
    rw [← hs hN (numberTail_sub k y),dist_eq_norm,← map_sub,sub_sub_cancel]
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    have h₁ := (numberTail_le (le_refl k) y).trans (hb k)
    have h₂ := ((W_numberTail N k y).trans (hb N))
    refine ((hp N (numberTail k y)).trans
      (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))).trans_lt ?_
    apply (mul_lt_mul_iff_right₀ (by positivity : 0 < (k:ℝ)+1)).mp
    linarith only [mul_le_mul_of_nonneg_right h₁ hc,hk',sq_nonneg (ε/2)]
  refine ⟨k,fun M hM N hN => ?_⟩
  refine (dist_triangle _ (L k (y-numberTail k y)) _).trans_lt ?_
  rw [dist_comm _ (L N y)]
  exact (add_lt_add (hnear M hM) (hnear N hN)).trans_eq (add_halves ε)

private theorem ladder_limit (L : ℕ → Space →L[ℂ] Space)
    (hp : ∀ N x, ‖L N x‖^2 ≤ ‖x‖ * ‖W N x‖)
    (hs : ∀ {n N : ℕ} {v : Space}, n ≤ N → ParticleCap v n → L N v = L n v)
    (hy : Tendsto yN atTop (𝓝 y)) (hb : ∀ N : ℕ, ‖W N (yN N)‖ ≤ C) :
    Tendsto (fun N => L N (yN N)) atTop (𝓝 (limUnder atTop fun N => L N y)) := by
  have hw := W_bound_of_tendsto hy hb
  have hlim := (ladder_cauchy L hp hs hw).tendsto_limUnder
  have hzero : Tendsto (fun N => ‖yN N - y‖ * (C+C)) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,zero_mul] using
      (hy.sub (tendsto_const_nhds (x:=y))).norm.mul_const (C+C)
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  filter_upwards [hzero.eventually (gt_mem_nhds (show 0 < (ε/2)^2 by positivity)),
    Metric.tendsto_nhds.mp hlim (ε/2) (half_pos he)] with N hN h
  refine (dist_triangle _ (L N y) _).trans_lt
    ((add_lt_add ?_ h).trans_eq (add_halves ε))
  rw [dist_eq_norm,← map_sub]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  refine (hp N _).trans_lt (lt_of_le_of_lt ?_ hN)
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [map_sub]
  exact (norm_sub_le _ _).trans (add_le_add (hb N) (hw N))

theorem creation_stable (i : AllMode) (hn : n ≤ N) (hx : ParticleCap x n) :
    creation i N 0 x = creation i n 0 x := by
  refine lp.ext (funext fun μ => ?_)
  by_cases h : i ∈ μ
  · obtain ⟨ν,rfl⟩ := Multiset.exists_cons_of_mem h
    simp only [creation_cons,Nat.add_zero]
    by_cases hv : x ν = 0
    · simp [raised,hv]
    rw [if_pos ((hx _ hv).trans hn),if_pos (hx _ hv)]
  rw [creation_absent _ _ _ _ h,creation_absent _ _ _ _ h]

theorem annihilation_stable (i : AllMode) (hn : n ≤ N) (hx : ParticleCap x n) :
    annihilation i N x = annihilation i n x := by
  refine lp.ext (funext fun μ => ?_)
  simp only [annihilation,creation_adjoint,Nat.add_zero]
  by_cases hv : x (i ::ₘ μ) = 0
  · simp [hv]
  have h := hx _ hv
  rw [Multiset.card_cons] at h
  rw [if_pos (by omega : μ.card ≤ N),if_pos (by omega : μ.card ≤ n)]

/-- Both limit definitions below are used only on the domain established by
the respective convergence theorems. No bounded extension is asserted. -/
def fullCreate (i : AllMode) (y : Space) : Space :=
  limUnder atTop fun N => creation i N 0 y

def fullAnnihilate (i : AllMode) (y : Space) : Space :=
  limUnder atTop fun N => annihilation i N y

theorem creation_strong (i : AllMode) (hy : Tendsto yN atTop (𝓝 y))
    (hb : ∀ N : ℕ, ‖W N (yN N)‖ ≤ C) :
    Tendsto (fun N => creation i N 0 (yN N)) atTop (𝓝 (fullCreate i y)) :=
  ladder_limit (fun N => creation i N 0) (creation_interpolation i)
    (fun h => creation_stable i h) hy hb

theorem annihilation_strong (i : AllMode) (hy : Tendsto yN atTop (𝓝 y))
    (hb : ∀ N : ℕ, ‖W N (yN N)‖ ≤ C) :
    Tendsto (fun N => annihilation i N (yN N)) atTop (𝓝 (fullAnnihilate i y)) :=
  ladder_limit (annihilation i) (annihilation_interpolation i)
    (fun h => annihilation_stable i h) hy hb

#print axioms creation_strong
#print axioms annihilation_strong
end ADM.Quantum.Osgood.Quadratic
