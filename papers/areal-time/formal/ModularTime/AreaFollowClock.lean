import ModularTime.AreaFollowRadial

/-! Uniform lower bound for exact differentiable clock paths satisfying
the doublet transition hypotheses. The transition matrices and their
differentiated radial form are hypotheses, not a quantization of gravity. -/
noncomputable section
namespace ModularTime.Gowdy.Follow
open Real Set Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1800000

structure Clock (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J N : ℕ) (t U : ℝ) where
  q : ℝ → H
  v : ℝ → H
  A : ℝ → ℕ → H →L[ℝ] H
  B : ℝ → ℕ → H →L[ℝ] H
  D : ℝ → ℕ → H →L[ℝ] H
  n : ℝ → ℕ → ℝ
  diff : ∀ u, HasDerivAt q (v u) u
  smooth : Continuous v
  start : q 0 = 0
  stop : q U = 0
  mass : action 0 U q = 1
  pairs : ∀ u, Transitions (kept J N) (A u) (B u)
  lower : ∀ j ∈ kept J N, ∀ u, HasDerivAt (fun r => A r j) (D u j) u
  upper : ∀ j ∈ kept J N, Continuous fun r => B r j
  deriv : ∀ j ∈ kept J N, Continuous fun r => D r j
  density : Continuous (bandRoot (kept J N) n)
  exc : ∀ u ∈ Icc 0 U, ∀ j ∈ kept J N, ‖A u j (q u)‖^2 ≤ n u j
  radial : ∀ u ∈ Icc 0 U, ∀ j ∈ kept J N,
    Radial ‖q u‖ (n u j) ((j+1:ℝ)*t*exp (u-U)) ⟪q u,D u j (q u)⟫_ℝ

namespace Clock
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {J N : ℕ} {t U : ℝ}

def energy (F : Clock H J N t U) := action 0 U (bandRoot (kept J N) F.n)
def defect (F : Clock H J N t U) := action 0 U F.v

theorem estimate (F : Clock H J N t U) (hp : 0 < t) (hu : 0 ≤ U)
    (hs : 0 < measureBand J N t) :
    √(measureBand J N t) ≤ √F.defect*(√F.energy+√(1+F.energy))+
        (4+2*(N*t))*√F.energy := by
  refine band_action (A:=F.A) (B:=F.B) (D:=F.D) (c:=weight t) (s:=kept J N)
    (C:=4+2*(N*t)) hu (fun _ _ => (tilt_pos _).le) hs (by positivity) F.diff F.smooth
    F.start F.stop F.mass F.pairs F.lower F.upper F.deriv F.density F.exc ?_
  intro u h j hj
  have ht : (j:ℝ)+1 ≤ N := by
    exact_mod_cast (show j+1 ≤ N from Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1)
  have he : exp (u-U) ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr h.2)
  exact radial_slope (norm_nonneg _) ((sq_nonneg _).trans (F.exc u h j hj)) (by positivity)
    (mul_le_of_le_one_right (by positivity) he)
    (mul_le_mul_of_nonneg_right ht hp.le) (F.radial u h j hj)

end Clock

theorem clock_floor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {J N : ℕ → ℕ} {t b : ℕ → ℝ} {U B : ℝ}
    (F : ∀ n, Clock H (J n) (N n) (t n) U) (hu : 0 ≤ U)
    (hp : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0)) (hj : ∀ n, J n ≤ N n)
    (hl : Tendsto (fun n => (J n:ℝ)*t n) atTop (𝓝 0))
    (hn : Tendsto (fun n => (N n:ℝ)*t n) atTop atTop)
    (hc : Tendsto (fun n => √(t n)*((N n:ℝ)*t n)) atTop (𝓝 0))
    (he : ∀ n, (F n).energy ≤ b n) (hb : Tendsto b atTop (𝓝 B)) :
    ∀ r < π/32*factor B^2, ∀ᶠ n in atTop, r < t n*(F n).defect := by
  have hm := band_mesh hp ht hl hn hj
  have hB : 0 ≤ B := ge_of_tendsto' hb fun n =>
    (action_nonneg hu _).trans (he n)
  have hk : Tendsto (fun n => √(t n)*(4+2*(N n*t n))) atTop (𝓝 0) := by
    have hz := (ht.sqrt.mul_const 4).add (hc.const_mul 2)
    norm_num at hz
    apply hz.congr'
    filter_upwards with n
    ring
  refine eventual_floor (by positivity) hB hp (fun n => action_nonneg hu _) hm hb hk ?_
  filter_upwards [hm.eventually (lt_mem_nhds (by positivity : (0:ℝ) < π/32))] with n h
  have hs : 0 < measureBand (J n) (N n) (t n) := pos_of_mul_pos_right h (hp n).le
  apply ((F n).estimate (hp n) hu hs).trans
  have ht' := hp n
  have he' := Real.sqrt_le_sqrt (he n)
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add he' (Real.sqrt_le_sqrt (add_le_add_left (he n) 1))) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left he' (by positivity))

end ModularTime.Gowdy.Follow
