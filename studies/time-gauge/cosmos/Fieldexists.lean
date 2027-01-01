import Fieldtones
import Fieldflow
import Everyfield

/- **Every smooth start at one size of space belongs to one state.**

There is one size of space `a`, and there are `n` fields that act on each other in any way. The equation without time is `K⁻² (∑ Ψ_xx - Ψ_aa) = V Ψ + 2 K⁻¹ E Ψ`. A start is the state and its slope in the size at one size `a₀`, as functions of the fields.

**What is proved.** Every start with `2 n + 2` orders belongs to a state that solves the equation for all sizes and all fields, if `V` and `E` have `2 n + 2` orders (`every_start`). It is the only one (`only_one`). If the start is zero where the field is larger than `R₀`, then the state is zero where the field is larger than `R₀ + |a - a₀|` (`stays_inside`). For these three `V` need not be positive and `E` need not be self-adjoint. Take the start `exp (i K S) A` with the slope `i K exp (i K S) A₁`, where `S` is real and `A` and `A₁` are zero for large fields. This is the usual form of a universe that grows or shrinks. Then the momenta at `a₀` have a bound that is the same for all `K ≥ 1`, so the state satisfies the condition `Fieldflow.Starts` (`good_start`, `many_states`). The same holds for a fixed start `φ₀` with the slope `K φ₁` (`fixed_start`).

**What this does not show.** The number `2 n + 2` of orders is what the proof uses; fewer may be enough. The state has two continuous slopes, and more are not shown. There is one size for all of space and a finite number of fields. Nothing is said about which start is the right one for our universe. -/
namespace Fieldexists
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Fieldwaves Fieldtones
open Fieldenergy (join join_zero join_succ join_all join_size join_place join_cont cone cone₁ cone_cut)

/-! ### Part A. What a state is near a point follows from its start -/

section
variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {φ : (Fin (n + 1) → ℝ) → W} {φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {φ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W}

/-- The difference of two functions with two slopes. -/
theorem two_sub {Ψ Ψ' : (Fin (n + 1) → ℝ) → W} {Ψ₁ Ψ₁' : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {Ψ₂ Ψ₂' : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W} (t : Two Ψ Ψ₁ Ψ₂) (t' : Two Ψ' Ψ₁' Ψ₂') :
    Two (fun q => Ψ q - Ψ' q) (fun i q => Ψ₁ i q - Ψ₁' i q) fun i j q => Ψ₂ i j q - Ψ₂' i j q where
  cont := t.cont.sub t'.cont
  cont₁ i := (t.cont₁ i).sub (t'.cont₁ i)
  cont₂ i j := (t.cont₂ i j).sub (t'.cont₂ i j)
  slope i q := (t.slope i q).sub (t'.slope i q)
  slope₁ i j q := (t.slope₁ i j q).sub (t'.slope₁ i j q)

/-- The distance of the field from `c`. -/
noncomputable def gap (c : Fin n → ℝ) (f : Fin n → ℝ) : ℝ := √(∑ x, (f x - c x) ^ 2)

theorem gap_cont (c : Fin n → ℝ) : Continuous (gap c) := by unfold gap; fun_prop

theorem gap_sq (c f : Fin n → ℝ) : gap c f ^ 2 = ∑ x, (f x - c x) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem gap_nonneg (c f : Fin n → ℝ) : 0 ≤ gap c f := Real.sqrt_nonneg _

theorem gap_place (c f : Fin n → ℝ) (x : Fin n) : |f x - c x| ≤ gap c f :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun x => (f x - c x) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x))

/-- The weight for the cone is zero or the point is in the cone. -/
theorem cone_in {c : Fin n → ℝ} {a₀ σ ρ s : ℝ} (ss : σ * σ = 1) (hs : s ≤ ρ) {f : Fin n → ℝ} (h : ρ - s ≤ gap c f) : cone c a₀ σ ρ (join (a₀ + σ * s) f) = 0 := by
  have e : ρ - σ * (a₀ + σ * s - a₀) = ρ - s := by linear_combination (-s) * ss
  simp only [cone, join_zero, join_succ, e]
  have := pow_le_pow_left₀ (sub_nonneg.mpr hs) h 2
  rw [gap_sq] at this
  rw [max_eq_right (by linarith), zero_pow two_ne_zero]

end

section
variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable {φ : (Fin (n + 1) → ℝ) → W} {φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {φ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W}

/-- The identity satisfies the conditions of the energy estimate. -/
theorem plain_firm (α β : ℝ) : Fieldenergy.Firm α β 1 0 (fun _ : Fin (n + 1) → ℝ => ContinuousLinearMap.id ℝ W) fun _ => 0 where
  low := one_pos
  grow := le_rfl
  cont := continuous_const
  cont₀ := continuous_const
  slope q := hasDerivAt_const _ _
  even q _ u v := rfl
  pos q _ u := by rw [one_mul, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  rate q _ u := by simp

/-- The energy with the weight of the cone grows at most at a fixed rate. Here the potential only needs a bound, and no sign. -/
theorem cone_rate (t : Fieldenergy.Twice φ φ₁ φ₂) {a₀ ρ L σ T : ℝ} {c : Fin n → ℝ} (hσ : |σ| = 1) (T1 : T ≤ ρ)
    (h : ∀ s ∈ Icc 0 T, ∀ f, gap c f < ρ - s → ‖∑ x : Fin n, φ₂ x.succ x.succ (join (a₀ + σ * s) f) - φ₂ 0 0 (join (a₀ + σ * s) f) - φ (join (a₀ + σ * s) f)‖ ≤ L * ‖φ (join (a₀ + σ * s) f)‖) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∃ G', HasDerivAt (fun a => ∫ f in Metric.closedBall c ρ, cone c a₀ σ ρ (join a f) * Fieldenergy.dens 1 (fun _ => ContinuousLinearMap.id ℝ W) φ φ₁ (join a f)) G' (a₀ + σ * s) ∧
      σ * G' ≤ (1 + L ^ 2) * ∫ f in Metric.closedBall c ρ, cone c a₀ σ ρ (join (a₀ + σ * s) f) * Fieldenergy.dens 1 (fun _ => ContinuousLinearMap.id ℝ W) φ φ₁ (join (a₀ + σ * s) f) := by
  have ss : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have F := plain_firm (n := n) (W := W) (a₀ + σ * s) (a₀ + σ * s)
  have X := cone_cut c a₀ σ ρ
  have kc : IsCompact (Metric.closedBall c ρ) := isCompact_closedBall c ρ
  have sr : 0 ≤ ρ - s := by linarith [hs.2]
  have e : ρ - σ * (a₀ + σ * s - a₀) = ρ - s := by linear_combination (-s) * ss
  have c0 := t.cont
  have c2 := t.cont₂
  have cS : Continuous fun q => ∑ x : Fin n, φ₂ x.succ x.succ q - φ₂ 0 0 q - φ q := ((continuous_finset_sum _ fun x _ => c2 _ _).sub (c2 0 0)).sub c0
  have off : ∀ f, ρ - s ≤ gap c f → cone c a₀ σ ρ (join (a₀ + σ * s) f) = 0 := fun f hf => cone_in ss (by linarith [hs.2]) hf
  obtain ⟨G', d, le⟩ := Fieldenergy.grows F one_pos t cS X kc (a := a₀ + σ * s) ⟨le_rfl, le_rfl⟩ (fun f => by
      show (1 : ℝ) ^ 2 • _ = φ _ + _
      rw [one_pow, one_smul, add_sub_cancel]) (fun f hf => Or.inl (off f (by
      by_contra hh
      push_neg at hh
      refine hf ((dist_pi_le_iff (by linarith [hs.1])).mpr fun x => ?_)
      rw [Real.dist_eq]
      linarith [gap_place c f x, hs.1]))) hσ (fun f => by unfold cone; positivity) (fun f => by
      simp only [cone₁, Fin.cases_zero, join_zero, join_succ, e]
      have := mul_nonneg (le_max_right ((ρ - s) ^ 2 - ∑ x : Fin n, (f x - c x) ^ 2) 0) sr
      nlinarith [this, ss]) (fun f => by
      simp only [cone₁, Fin.cases_zero, Fin.cases_succ, join_zero, join_succ, e, mul_pow, neg_sq, ← Finset.mul_sum]
      rw [show σ ^ 2 = 1 by rw [sq, ss]]
      rcases le_total ((ρ - s) ^ 2 - ∑ x : Fin n, (f x - c x) ^ 2) 0 with u | u
      · rw [max_eq_right u]; simp
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith)
  refine ⟨G', d, le.trans ?_⟩
  have cd := Fieldenergy.dens_cont (κ := 1) F.cont t.cont t.cont₁
  have cX := X.cont
  have cj : Continuous fun f : Fin n → ℝ => join (a₀ + σ * s) f := by fun_prop
  have I1 : IntegrableOn (fun f => cone c a₀ σ ρ (join (a₀ + σ * s) f) * ‖∑ x : Fin n, φ₂ x.succ x.succ (join (a₀ + σ * s) f) - φ₂ 0 0 (join (a₀ + σ * s) f) - φ (join (a₀ + σ * s) f)‖ ^ 2) (Metric.closedBall c ρ) := ((cX.comp cj).mul ((cS.comp cj).norm.pow 2)).continuousOn.integrableOn_compact kc
  have I2 : IntegrableOn (fun f => L ^ 2 * (cone c a₀ σ ρ (join (a₀ + σ * s) f) * Fieldenergy.dens 1 (fun _ => ContinuousLinearMap.id ℝ W) φ φ₁ (join (a₀ + σ * s) f))) (Metric.closedBall c ρ) := (by fun_prop : Continuous _).continuousOn.integrableOn_compact kc
  have m := integral_mono I1 I2 fun f => by
    beta_reduce
    rcases lt_or_ge (gap c f) (ρ - s) with g | g
    · have a := pow_le_pow_left₀ (norm_nonneg _) (h s hs f g) 2
      have b : ‖φ (join (a₀ + σ * s) f)‖ ^ 2 ≤ Fieldenergy.dens 1 (fun _ => ContinuousLinearMap.id ℝ W) φ φ₁ (join (a₀ + σ * s) f) := by
        unfold Fieldenergy.dens
        rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
        exact le_add_of_nonneg_left (by positivity)
      rw [mul_pow] at a
      have k0 : 0 ≤ cone c a₀ σ ρ (join (a₀ + σ * s) f) := by unfold cone; positivity
      have := mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left b (sq_nonneg L))) k0
      linarith
    · rw [off f g, zero_mul, zero_mul, mul_zero]
  rw [integral_const_mul] at m
  rw [inv_one, one_pow, one_mul]
  linarith

/-- **What is zero at the start is zero in the whole cone.** The equation has to hold in the cone only, and the potential only needs a bound there. -/
theorem still_real (t : Fieldenergy.Twice φ φ₁ φ₂) {a₀ ρ L : ℝ} {c : Fin n → ℝ}
    (h : ∀ q : Fin (n + 1) → ℝ, |q 0 - a₀| + gap c (tail q) < ρ → ‖∑ x : Fin n, φ₂ x.succ x.succ q - φ₂ 0 0 q - φ q‖ ≤ L * ‖φ q‖)
    (data : ∀ f, gap c f < ρ → φ (join a₀ f) = 0 ∧ φ₁ 0 (join a₀ f) = 0) {q : Fin (n + 1) → ℝ} (hq : |q 0 - a₀| + gap c (tail q) < ρ) : φ q = 0 ∧ ∀ i, φ₁ i q = 0 := by
  have g0 := gap_nonneg c (tail q)
  obtain ⟨T, hT⟩ : ∃ T, T = |q 0 - a₀| := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; exact abs_nonneg _
  rw [← hT] at hq
  have Tρ : T < ρ := by linarith
  obtain ⟨σ, hσ, hend, -⟩ := Fieldenergy.way (α := a₀ - T) (β := a₀ + T) (a₀ := a₀) (a := q 0) ⟨by linarith, by linarith⟩ (by
    have := abs_le.mp hT.ge
    constructor <;> linarith [this.1, this.2])
  rw [← hT] at hend
  have ss : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have rate := fun s hs => cone_rate t (c := c) (a₀ := a₀) (L := L) hσ Tρ.le (fun s hs f hf => h _ (by
    rw [join_zero, tail_join, add_sub_cancel_left, abs_mul, hσ, one_mul, abs_of_nonneg hs.1]; linarith)) (s := s) hs
  have le := Fieldenergy.bounded (c := 1 + L ^ 2) (D := 0) (σ := σ) (a₀ := a₀) (by linarith [sq_nonneg L]) le_rfl T0 (fun s hs => by
    obtain ⟨G', d, -⟩ := rate s hs
    exact d.differentiableAt.hasDerivAt) fun s hs => by
    obtain ⟨G', d, l⟩ := rate s hs
    rw [d.deriv, add_zero]
    exact l
  have start : ∀ f, cone c a₀ σ ρ (join a₀ f) * Fieldenergy.dens 1 (fun _ => ContinuousLinearMap.id ℝ W) φ φ₁ (join a₀ f) = 0 := fun f => by
    rcases lt_or_ge (gap c f) ρ with g | g
    · have near : ∀ᶠ f in 𝓝 f, gap c f < ρ := (isOpen_lt (gap_cont c) continuous_const).mem_nhds g
      have z1 : ∀ i, φ₁ i (join a₀ f) = 0 := fun i => by
        refine Fin.cases (data f g).2 (fun x => ?_) i
        have sl : HasDerivAt (fun t : ℝ => φ (join a₀ (f + t • along x))) (φ₁ x.succ (join a₀ f)) 0 := by simpa only [join_place] using t.slope x.succ (join a₀ f)
        exact Fieldenergy.slope_out (g := fun f => φ (join a₀ f)) sl (near.mono fun g hg => (data g hg).1)
      simp [Fieldenergy.dens, z1, (data f g).1]
    · have := cone_in (a₀ := a₀) (s := 0) ss (by linarith) (by linarith : ρ - 0 ≤ gap c f)
      rw [mul_zero, add_zero] at this
      rw [this, zero_mul]
  have cont : Continuous fun f => cone c a₀ σ ρ (join (q 0) f) * Fieldenergy.dens 1 (fun _ => ContinuousLinearMap.id ℝ W) φ φ₁ (join (q 0) f) := by
    have := Fieldenergy.dens_cont (κ := 1) (B := fun _ => ContinuousLinearMap.id ℝ W) continuous_const t.cont t.cont₁
    have := (cone_cut c a₀ σ ρ).cont
    fun_prop
  have d0 : ∀ p, 0 ≤ Fieldenergy.dens 1 (fun _ => ContinuousLinearMap.id ℝ W) φ φ₁ p := fun p => by
    unfold Fieldenergy.dens
    rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]; positivity
  have nn : 0 ≤ fun f => cone c a₀ σ ρ (join (q 0) f) * Fieldenergy.dens 1 (fun _ => ContinuousLinearMap.id ℝ W) φ φ₁ (join (q 0) f) := fun f => mul_nonneg (by unfold cone; positivity) (d0 _)
  simp only [hend, start, integral_zero, add_zero, mul_zero] at le
  have out : ∀ f ∉ Metric.closedBall c ρ, cone c a₀ σ ρ (join (q 0) f) * Fieldenergy.dens 1 (fun _ => ContinuousLinearMap.id ℝ W) φ φ₁ (join (q 0) f) = 0 := fun f hf => by
    rw [← hend, cone_in ss Tρ.le, zero_mul]
    by_contra hh
    push_neg at hh
    refine hf ((dist_pi_le_iff (by linarith)).mpr fun x => ?_)
    rw [Real.dist_eq]
    linarith [gap_place c f x]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero out] at le
  have all := (Continuous.ae_eq_iff_eq volume cont continuous_const).mp ((integral_eq_zero_iff_of_nonneg nn (cont.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall c ρ) out))).mp (le_antisymm le (integral_nonneg nn)))
  have at' : cone c a₀ σ ρ (join (q 0) (tail q)) * Fieldenergy.dens 1 (fun _ => ContinuousLinearMap.id ℝ W) φ φ₁ (join (q 0) (tail q)) = 0 := congrFun all (tail q)
  have tip : 0 < cone c a₀ σ ρ (join (q 0) (tail q)) := by
    have e : ρ - σ * (q 0 - a₀) = ρ - T := by rw [← hend]; linear_combination (-T) * ss
    have := pow_lt_pow_left₀ (by linarith : gap c (tail q) < ρ - T) g0 two_ne_zero
    rw [gap_sq] at this
    simp only [cone, join_zero, join_succ, e]
    exact pow_pos (lt_max_of_lt_left (by linarith)) 2
  have z : Fieldenergy.dens 1 (fun _ => ContinuousLinearMap.id ℝ W) φ φ₁ q = 0 := by
    have := (mul_eq_zero.mp at').resolve_left tip.ne'
    rwa [show join (q 0) (tail q) = q from join_all q] at this
  unfold Fieldenergy.dens at z
  rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_pow, one_mul] at z
  have p2 : 0 ≤ ∑ i, ‖φ₁ i q‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have p1 := sq_nonneg ‖φ q‖
  refine ⟨by simpa using (by linarith : ‖φ q‖ ^ 2 = 0), fun i => ?_⟩
  simpa using (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp (by linarith : ∑ i, ‖φ₁ i q‖ ^ 2 = 0) i (Finset.mem_univ i)
end

section
variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The part of the equation with the slopes: the second slopes along the field less the second slope in the size. -/
def box₂ (Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (q : Fin (n + 1) → ℝ) : W := ∑ x : Fin n, Ψ₂ x.succ x.succ q - Ψ₂ 0 0 q

/-- The points from where `c` at the size `a₀` is nearer than `ρ`, if the size and the field are added. -/
def tent (a₀ : ℝ) (c : Fin n → ℝ) (ρ : ℝ) : Set (Fin (n + 1) → ℝ) := {q | |q 0 - a₀| + gap c (tail q) < ρ}

theorem tent_open (a₀ : ℝ) (c : Fin n → ℝ) (ρ : ℝ) : IsOpen (tent a₀ c ρ) := by
  have := (gap_cont c).comp (tail_cont (n := n))
  exact isOpen_lt ((by fun_prop : Continuous fun q : Fin (n + 1) → ℝ => |q 0 - a₀|).add this) continuous_const

/-- A tent is in a ball. -/
theorem tent_ball {a₀ : ℝ} {c : Fin n → ℝ} {ρ : ℝ} {q : Fin (n + 1) → ℝ} (h : q ∈ tent a₀ c ρ) : q ∈ Metric.closedBall (join a₀ c) ρ := by
  have h' : |q 0 - a₀| + gap c (tail q) < ρ := h
  have g0 := gap_nonneg c (tail q)
  have a0 := abs_nonneg (q 0 - a₀)
  refine (dist_pi_le_iff (by linarith)).mpr fun i => Fin.cases ?_ (fun x => ?_) i
  · rw [Real.dist_eq, join_zero]; linarith
  · rw [Real.dist_eq, join_succ]
    have : |q x.succ - c x| ≤ gap c (tail q) := gap_place c (tail q) x
    linarith

/-- **Two solutions with the same start are the same in the whole cone.** The potential is continuous. Nothing is asked of its sign. -/
theorem same {B : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (cB : Continuous B) {a₀ ρ : ℝ} {c : Fin n → ℝ} {Ψ Ψ' : (Fin (n + 1) → ℝ) → W} {Ψ₁ Ψ₁' : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {Ψ₂ Ψ₂' : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W} (t : Two Ψ Ψ₁ Ψ₂) (t' : Two Ψ' Ψ₁' Ψ₂')
    (h : ∀ q ∈ tent a₀ c ρ, box₂ Ψ₂ q = B q (Ψ q)) (h' : ∀ q ∈ tent a₀ c ρ, box₂ Ψ₂' q = B q (Ψ' q)) (data : ∀ f, gap c f < ρ → Ψ (join a₀ f) = Ψ' (join a₀ f) ∧ Ψ₁ 0 (join a₀ f) = Ψ₁' 0 (join a₀ f)) :
    ∀ q ∈ tent a₀ c ρ, Ψ q = Ψ' q ∧ (∀ i, Ψ₁ i q = Ψ₁' i q) ∧ ∀ i j, Ψ₂ i j q = Ψ₂' i j q := by
  letI := InnerProductSpace.complexToReal (G := W)
  have d := two_sub t t'
  obtain ⟨L, hL⟩ := (isCompact_closedBall (join a₀ c) ρ).exists_bound_of_continuousOn (f := fun q => B q - 1) (cB.sub continuous_const).continuousOn
  have z : ∀ q ∈ tent a₀ c ρ, Ψ q - Ψ' q = 0 ∧ ∀ i, Ψ₁ i q - Ψ₁' i q = 0 := fun q hq => by
    refine still_real (φ := fun q => Ψ q - Ψ' q) (φ₁ := fun i q => Ψ₁ i q - Ψ₁' i q) (φ₂ := fun i j q => Ψ₂ i j q - Ψ₂' i j q) (L := L) ⟨d.cont, d.cont₁, d.cont₂, d.slope, d.slope₁⟩ (fun q hq => ?_) (fun f hf => ?_) hq
    · have e : ∑ x : Fin n, (Ψ₂ x.succ x.succ q - Ψ₂' x.succ x.succ q) - (Ψ₂ 0 0 q - Ψ₂' 0 0 q) - (Ψ q - Ψ' q) = (B q - 1) (Ψ q - Ψ' q) := by
        rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_sub, ← h q hq, ← h' q hq, box₂, box₂, Finset.sum_sub_distrib]
        abel
      rw [e]
      exact ((B q - 1).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hL q (tent_ball hq)) (norm_nonneg _))
    · exact ⟨sub_eq_zero.mpr (data f hf).1, sub_eq_zero.mpr (data f hf).2⟩
  refine fun q hq => ⟨sub_eq_zero.mp (z q hq).1, fun i => sub_eq_zero.mp ((z q hq).2 i), fun i j => sub_eq_zero.mp ?_⟩
  exact Fieldenergy.slope_out (d.slope₁ i j q) (Filter.eventually_of_mem ((tent_open a₀ c ρ).mem_nhds hq) fun p hp => (z p hp).2 i)

/-- Two slopes at each point are enough near each point. -/
theorem two_local {Ψ : (Fin (n + 1) → ℝ) → W} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W}
    (h : ∀ q, ∃ U ∈ 𝓝 q, ∃ Φ Φ₁ Φ₂, Two Φ Φ₁ Φ₂ ∧ ∀ p ∈ U, Ψ p = Φ p ∧ (∀ i, Ψ₁ i p = Φ₁ i p) ∧ ∀ i j, Ψ₂ i j p = Φ₂ i j p) : Two Ψ Ψ₁ Ψ₂ := by
  have c : ∀ {g : (Fin (n + 1) → ℝ) → W}, (∀ q, ∃ g', Continuous g' ∧ g =ᶠ[𝓝 q] g') → Continuous g := fun hg => continuous_iff_continuousAt.mpr fun q => by
    obtain ⟨g', c, e⟩ := hg q
    exact c.continuousAt.congr e.symm
  have s : ∀ {g g' : (Fin (n + 1) → ℝ) → W} {e : Fin (n + 1) → ℝ}, (∀ q, ∃ G G' : (Fin (n + 1) → ℝ) → W, Slope e G G' ∧ g =ᶠ[𝓝 q] G ∧ g' q = G' q) → Slope e g g' := fun {g g' e} hg q => by
    obtain ⟨G, G', d, e1, e2⟩ := hg q
    have l : Filter.Tendsto (fun t : ℝ => q + t • e) (𝓝 0) (𝓝 q) := by
      have : Continuous fun t : ℝ => q + t • e := by fun_prop
      simpa using this.tendsto 0
    rw [e2]
    exact (d q).congr_of_eventuallyEq (l.eventually e1)
  refine ⟨c fun q => ?_, fun i => c fun q => ?_, fun i j => c fun q => ?_, fun i => s fun q => ?_, fun i j => s fun q => ?_⟩ <;> obtain ⟨U, hU, Φ, Φ₁, Φ₂, t, e⟩ := h q
  · exact ⟨_, t.cont, Filter.eventually_of_mem hU fun p hp => (e p hp).1⟩
  · exact ⟨_, t.cont₁ i, Filter.eventually_of_mem hU fun p hp => (e p hp).2.1 i⟩
  · exact ⟨_, t.cont₂ i j, Filter.eventually_of_mem hU fun p hp => (e p hp).2.2 i j⟩
  · exact ⟨_, _, t.slope i, Filter.eventually_of_mem hU fun p hp => (e p hp).1, (e q (mem_of_mem_nhds hU)).2.1 i⟩
  · exact ⟨_, _, t.slope₁ i j, Filter.eventually_of_mem hU fun p hp => (e p hp).2.1 i, (e q (mem_of_mem_nhds hU)).2.2 i j⟩

/-- A field that is nearer to `0` than `ρ` is in the ball. -/
theorem small_ball {ρ : ℝ} {f : Fin n → ℝ} (hf : gap 0 f < ρ) : f ∈ Metric.closedBall 0 ρ := by
  refine (dist_pi_le_iff (by linarith [gap_nonneg 0 f])).mpr fun x => ?_
  rw [Real.dist_eq]
  exact (gap_place 0 f x).trans hf.le

/-- **Every smooth start has a solution for all sizes and all fields.** The potential `B` can be any function with values in the operators that has `2 n + 2` orders, and the same is asked of the start. -/
theorem all_sizes [CompleteSpace W] {B : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (sB : ContDiff ℝ (2 * n + 2 : ℕ) B) {φ₀ φ₁ : (Fin n → ℝ) → W} (s₀ : ContDiff ℝ (2 * n + 2 : ℕ) φ₀) (s₁ : ContDiff ℝ (2 * n + 2 : ℕ) φ₁) (a₀ : ℝ) :
    ∃ Ψ Ψ₁ Ψ₂, Two Ψ Ψ₁ Ψ₂ ∧ (∀ q, box₂ Ψ₂ q = B q (Ψ q)) ∧ ∀ f, Ψ (join a₀ f) = φ₀ f ∧ Ψ₁ 0 (join a₀ f) = φ₁ f := by
  choose Φ Φ₁ Φ₂ two eq st using fun N : ℕ => near sB s₀ s₁ a₀ (ρ := (N : ℝ) + 1) (by positivity)
  have agree : ∀ N M : ℕ, N ≤ M → ∀ q ∈ tent a₀ 0 ((N : ℝ) + 1), Φ N q = Φ M q ∧ (∀ i, Φ₁ N i q = Φ₁ M i q) ∧ ∀ i j, Φ₂ N i j q = Φ₂ M i j q := fun N M NM => by
    have NM' : (N : ℝ) ≤ M := by exact_mod_cast NM
    have le : (N : ℝ) + 1 ≤ M + 1 := by linarith
    refine same sB.continuous (two N) (two M) (fun q hq => eq N q (tent_ball hq)) (fun q hq => eq M q (Metric.closedBall_subset_closedBall le (tent_ball hq))) fun f hf => ?_
    have h1 := st N f (small_ball hf)
    have h2 := st M f (Metric.closedBall_subset_closedBall le (small_ball hf))
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
  obtain ⟨ν, hν⟩ : ∃ ν : (Fin (n + 1) → ℝ) → ℕ, ∀ q, q ∈ tent a₀ 0 ((ν q : ℝ) + 1) := ⟨fun q => ⌊|q 0 - a₀| + gap 0 (tail q)⌋₊, fun q => Nat.lt_floor_add_one (|q 0 - a₀| + gap 0 (tail q))⟩
  have all : ∀ N : ℕ, ∀ q ∈ tent a₀ 0 ((N : ℝ) + 1), Φ (ν q) q = Φ N q ∧ (∀ i, Φ₁ (ν q) i q = Φ₁ N i q) ∧ ∀ i j, Φ₂ (ν q) i j q = Φ₂ N i j q := fun N q hq => by
    rcases le_total (ν q) N with l | l
    · exact agree _ _ l q (hν q)
    · have := agree _ _ l q hq
      exact ⟨this.1.symm, fun i => (this.2.1 i).symm, fun i j => (this.2.2 i j).symm⟩
  refine ⟨fun q => Φ (ν q) q, fun i q => Φ₁ (ν q) i q, fun i j q => Φ₂ (ν q) i j q, two_local fun q => ⟨_, (tent_open a₀ 0 _).mem_nhds (hν q), _, _, _, two (ν q), all (ν q)⟩, fun q => eq (ν q) q (tent_ball (hν q)), fun f => ?_⟩
  have h := hν (join a₀ f)
  refine st _ f (small_ball ?_)
  have h' : |a₀ - a₀| + gap 0 f < (ν (join a₀ f) : ℝ) + 1 := h
  rwa [sub_self, abs_zero, zero_add] at h'

/-! ### Part B. The equation of one size and interacting fields -/

/-- The potential and the energy of the content together. -/
noncomputable def mixed (K : ℝ) (V : (Fin (n + 1) → ℝ) → ℝ) (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W) (q : Fin (n + 1) → ℝ) : W →L[ℂ] W := (K ^ 2 * V q) • 1 + (2 * K) • E q

theorem mixed_smooth (K : ℝ) {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {m : ℕ} (sV : ContDiff ℝ m V) (sE : ContDiff ℝ m E) : ContDiff ℝ m (mixed K V E) :=
  ((contDiff_const.mul sV).smul contDiff_const).add (sE.const_smul (2 * K))

/-- The metric of `Fieldflow` is the metric of `Everyfield`, so its theorems apply to these states. -/
theorem same_metric : Fieldflow.flat n = Everyfield.metric := rfl

/-- The two ways to write the equation. -/
theorem same_equation {K : ℝ} (K0 : K ≠ 0) {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {Ψ : (Fin (n + 1) → ℝ) → W} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W} :
    Strongweak.Solves univ K Everyfield.metric 0 0 0 0 V E Ψ Ψ₁ Ψ₂ ↔ Two Ψ Ψ₁ Ψ₂ ∧ ∀ q, box₂ Ψ₂ q = mixed K V E q (Ψ q) := by
  have KC : (K : ℂ) ≠ 0 := by exact_mod_cast K0
  have m : ∀ q, ∑ i, ∑ j, (Everyfield.metric q i j : ℂ) • Ψ₂ i j q = box₂ Ψ₂ q := fun q => by
    have a : ∀ i, ∑ j, (Everyfield.metric q i j : ℂ) • Ψ₂ i j q = (if i = 0 then (-1 : ℂ) else 1) • Ψ₂ i i q := fun i => by
      rw [Finset.sum_eq_single i (fun j _ h => by rw [Everyfield.metric, if_neg (Ne.symm h), Complex.ofReal_zero, zero_smul]) fun h => absurd (Finset.mem_univ i) h, Everyfield.metric, if_pos rfl]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun i _ => a i, Fin.sum_univ_succ, box₂, if_pos rfl]
    simp only [Fin.succ_ne_zero, if_false, one_smul, neg_smul]
    abel
  have e : ∀ q, ((K : ℂ)⁻¹ ^ 2 • box₂ Ψ₂ q = (V q : ℂ) • Ψ q + (2 * (K : ℂ)⁻¹) • E q (Ψ q)) ↔ box₂ Ψ₂ q = mixed K V E q (Ψ q) := fun q => by
    have r : mixed K V E q (Ψ q) = (K : ℂ) ^ 2 • ((V q : ℂ) • Ψ q + (2 * (K : ℂ)⁻¹) • E q (Ψ q)) := by
      rw [mixed, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, smul_add, smul_smul, smul_smul, ← Complex.coe_smul, ← Complex.coe_smul (2 * K)]
      congr 2
      · push_cast; rfl
      · push_cast; field_simp
    rw [r, inv_pow]
    exact inv_smul_eq_iff₀ (pow_ne_zero 2 KC)
  constructor
  · intro s
    refine ⟨⟨continuousOn_univ.mp s.cont, fun i => continuousOn_univ.mp (s.cont₁ i), fun i j => continuousOn_univ.mp (s.cont₂ i j), fun i q => s.slope i q (mem_univ q), fun i j q => s.slope₁ i j q (mem_univ q)⟩, fun q => (e q).mp ?_⟩
    have := s.equation q (mem_univ q)
    rw [m] at this
    simpa using this
  · rintro ⟨t, h⟩
    refine ⟨t.cont.continuousOn, fun i => (t.cont₁ i).continuousOn, fun i j => (t.cont₂ i j).continuousOn, fun i q _ => t.slope i q, fun i j q _ => t.slope₁ i j q, fun q _ => ?_⟩
    rw [m]
    simpa using (e q).mpr (h q)

/-- **Every smooth start belongs to a state.** There is one size of space and there are `n` fields that act on each other in any way. Give the state and its slope in the size at the one size `a₀`, as any functions of the fields with `2 n + 2` orders. Then there is a state for all sizes and all fields that solves the equation without time and has this start. `V` and `E` have `2 n + 2` orders. `V` need not be positive, `E` need not be self-adjoint, and the start need not be zero for large fields. -/
theorem every_start [CompleteSpace W] {K : ℝ} (K0 : K ≠ 0) {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (sV : ContDiff ℝ (2 * n + 2 : ℕ) V) (sE : ContDiff ℝ (2 * n + 2 : ℕ) E) (a₀ : ℝ)
    {φ₀ φ₁ : (Fin n → ℝ) → W} (s₀ : ContDiff ℝ (2 * n + 2 : ℕ) φ₀) (s₁ : ContDiff ℝ (2 * n + 2 : ℕ) φ₁) :
    ∃ Ψ Ψ₁ Ψ₂, Strongweak.Solves univ K Everyfield.metric 0 0 0 0 V E Ψ Ψ₁ Ψ₂ ∧ ∀ f, Ψ (join a₀ f) = φ₀ f ∧ Ψ₁ 0 (join a₀ f) = φ₁ f := by
  obtain ⟨Ψ, Ψ₁, Ψ₂, t, e, st⟩ := all_sizes (mixed_smooth K sV sE) s₀ s₁ a₀
  exact ⟨Ψ, Ψ₁, Ψ₂, (same_equation K0).mpr ⟨t, e⟩, st⟩

/-- **The start fixes the state.** Two states with the same start at one size are the same at all sizes, with all slopes. Nothing is asked of the start for large fields. -/
theorem only_one {K : ℝ} (K0 : K ≠ 0) {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (cV : Continuous V) (cE : Continuous E) {a₀ : ℝ} {Ψ Ψ' : (Fin (n + 1) → ℝ) → W} {Ψ₁ Ψ₁' : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {Ψ₂ Ψ₂' : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W}
    (s : Strongweak.Solves univ K Everyfield.metric 0 0 0 0 V E Ψ Ψ₁ Ψ₂) (s' : Strongweak.Solves univ K Everyfield.metric 0 0 0 0 V E Ψ' Ψ₁' Ψ₂') (data : ∀ f, Ψ (join a₀ f) = Ψ' (join a₀ f) ∧ Ψ₁ 0 (join a₀ f) = Ψ₁' 0 (join a₀ f)) : Ψ = Ψ' ∧ Ψ₁ = Ψ₁' ∧ Ψ₂ = Ψ₂' := by
  have c : Continuous (mixed K V E) := contDiff_zero.mp (mixed_smooth (m := 0) K (contDiff_zero.mpr cV) (contDiff_zero.mpr cE))
  have h : ∀ q, _ := fun q => same c (c := 0) (a₀ := a₀) (ρ := |q 0 - a₀| + gap 0 (tail q) + 1) ((same_equation K0).mp s).1 ((same_equation K0).mp s').1 (fun q _ => ((same_equation K0).mp s).2 q) (fun q _ => ((same_equation K0).mp s').2 q) (fun f _ => data f) q (show |q 0 - a₀| + gap 0 (tail q) < _ from lt_add_one _)
  exact ⟨funext fun q => (h q).1, funext fun i => funext fun q => (h q).2.1 i, funext fun i => funext fun j => funext fun q => (h q).2.2 i j⟩

/-- **A start with bounded fields gives a state with bounded fields at each size.** If the start is zero where the field is larger than `R₀`, then the state is zero where the field is larger than `R₀ + |a - a₀|`. `V` need not be positive. -/
theorem stays_inside {K : ℝ} (K0 : K ≠ 0) {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (cV : Continuous V) (cE : Continuous E) {a₀ R₀ : ℝ} (R0 : 0 ≤ R₀) {Ψ : (Fin (n + 1) → ℝ) → W} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W}
    (s : Strongweak.Solves univ K Everyfield.metric 0 0 0 0 V E Ψ Ψ₁ Ψ₂) (data : ∀ f : Fin n → ℝ, R₀ ^ 2 < ∑ x, f x ^ 2 → Ψ (join a₀ f) = 0 ∧ Ψ₁ 0 (join a₀ f) = 0) {q : Fin (n + 1) → ℝ} (far : R₀ + |q 0 - a₀| < √(∑ x : Fin n, q x.succ ^ 2)) : Ψ q = 0 ∧ ∀ i, Ψ₁ i q = 0 := by
  have c : Continuous (mixed K V E) := contDiff_zero.mp (mixed_smooth (m := 0) K (contDiff_zero.mpr cV) (contDiff_zero.mpr cE))
  obtain ⟨t, e⟩ := (same_equation K0).mp s
  have none : Two (fun _ => (0 : W)) (fun (_ : Fin (n + 1)) _ => (0 : W)) fun _ _ (_ : Fin (n + 1) → ℝ) => (0 : W) := ⟨continuous_const, fun _ => continuous_const, fun _ _ => continuous_const, fun _ _ => hasDerivAt_const _ _, fun _ _ _ => hasDerivAt_const _ _⟩
  obtain ⟨ρ, h1, h2⟩ := exists_between (show |q 0 - a₀| < √(∑ x : Fin n, q x.succ ^ 2) - R₀ by linarith)
  have ρ0 : 0 < ρ := (abs_nonneg _).trans_lt h1
  have self : gap (tail q) (tail q) = 0 := by simp [gap]
  have h := same c (c := tail q) (a₀ := a₀) (ρ := ρ) t none (fun q _ => e q) (fun q _ => by simp [box₂]) (fun f hf => by
    have g := pow_lt_pow_left₀ hf (gap_nonneg _ _) two_ne_zero
    rw [gap_sq] at g
    exact data f ((Real.lt_sqrt R0).mp (Fieldenergy.far_out ρ0.le g (by show R₀ + ρ < √(∑ x : Fin n, q x.succ ^ 2); linarith)))) q (by
    show |q 0 - a₀| + gap (tail q) (tail q) < ρ
    rw [self, add_zero]; exact h1)
  exact ⟨h.1, h.2.1⟩
end

/-! ### Part C. Starts that are universes which grow or shrink -/

section
variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The slope of a smooth function along the field at the place `x`. -/
noncomputable def lean {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : Fin n) (g : (Fin n → ℝ) → X) (f : Fin n → ℝ) : X := fderiv ℝ g f (along x)

theorem lean_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} {g : (Fin n → ℝ) → X} (s : ContDiff ℝ (m + 1 : ℕ) g) (x : Fin n) : ContDiff ℝ m (lean x g) := (s.fderiv_right (by norm_cast)).clm_apply contDiff_const

theorem lean_slope {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : (Fin n → ℝ) → X} (s : ContDiff ℝ 1 g) (x : Fin n) : Slope (along x) g (lean x g) := fun q => by
  have d : HasFDerivAt g (fderiv ℝ g q) (q + (0 : ℝ) • along x) := by
    rw [zero_smul, add_zero]
    exact (s.differentiable le_rfl q).hasFDerivAt
  have l : HasDerivAt (fun t : ℝ => q + t • along x) (along x) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (along x)).const_add q
  exact d.comp_hasDerivAt 0 l

/-- **A fast phase `K S` with a slow amplitude `A`.** -/
noncomputable def fast (K : ℝ) (S : (Fin n → ℝ) → ℝ) (A : (Fin n → ℝ) → W) (f : Fin n → ℝ) : W := Complex.exp (Complex.I * (K * S f : ℝ)) • A f

/-- The amplitude of the slope. -/
noncomputable def slow (K : ℝ) (S : (Fin n → ℝ) → ℝ) (x : Fin n) (A : (Fin n → ℝ) → W) (f : Fin n → ℝ) : W := (Complex.I * (K * lean x S f : ℝ)) • A f + lean x A f

theorem phase_norm (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I r

theorem fast_norm (K : ℝ) (S : (Fin n → ℝ) → ℝ) (A : (Fin n → ℝ) → W) (f : Fin n → ℝ) : ‖fast K S A f‖ = ‖A f‖ := by rw [fast, norm_smul, phase_norm, one_mul]

theorem phase_smooth (K : ℝ) {S : (Fin n → ℝ) → ℝ} {m : ℕ} (sS : ContDiff ℝ m S) : ContDiff ℝ m fun f => Complex.exp (Complex.I * (K * S f : ℝ)) :=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul sS))).cexp

theorem fast_smooth (K : ℝ) {S : (Fin n → ℝ) → ℝ} {A : (Fin n → ℝ) → W} {m : ℕ} (sS : ContDiff ℝ m S) (sA : ContDiff ℝ m A) : ContDiff ℝ m (fast K S A) :=
  ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] W →L[ℝ] W).contDiff.comp (phase_smooth K sS)).clm_apply sA

/-- The slope of a fast phase with an amplitude. -/
theorem fast_slope (K : ℝ) {S : (Fin n → ℝ) → ℝ} {A A' : (Fin n → ℝ) → W} (sS : ContDiff ℝ 1 S) {x : Fin n} (d : Slope (along x) A A') : Slope (along x) (fast K S A) (fast K S fun f => (Complex.I * (K * lean x S f : ℝ)) • A f + A' f) := fun f => by
  have a := ((((lean_slope sS x f).const_mul K).ofReal_comp).const_mul Complex.I).cexp
  have := a.smul (d f)
  simp only [zero_smul, add_zero] at this
  refine this.congr_deriv ?_
  rw [fast, smul_add, smul_smul, add_comm]

/-- A bound for the slopes of a start, which does not depend on `K`. -/
noncomputable def rough₁ (S : (Fin n → ℝ) → ℝ) (A : (Fin n → ℝ) → W) (x : Fin n) (f : Fin n → ℝ) : ℝ := |lean x S f| * ‖A f‖ + ‖lean x A f‖

/-- The same for two slopes. -/
noncomputable def rough₂ (S : (Fin n → ℝ) → ℝ) (A : (Fin n → ℝ) → W) (y x : Fin n) (f : Fin n → ℝ) : ℝ :=
  |lean x S f| * (|lean y S f| * ‖A f‖ + ‖lean y A f‖) + (|lean x (lean y S) f| * ‖A f‖ + |lean y S f| * ‖lean x A f‖) + ‖lean x (lean y A) f‖

theorem slow_le {K : ℝ} (K1 : 1 ≤ K) (S : (Fin n → ℝ) → ℝ) (A : (Fin n → ℝ) → W) (x : Fin n) (f : Fin n → ℝ) : ‖slow K S x A f‖ ≤ K * rough₁ S A x f := by
  have K0 : 0 ≤ K := by linarith
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg K0, rough₁]
  have := le_mul_of_one_le_left (norm_nonneg (lean x A f)) K1
  linarith

/-- The slope of the amplitude of the slope. -/
noncomputable def slow' (K : ℝ) (S : (Fin n → ℝ) → ℝ) (y x : Fin n) (A : (Fin n → ℝ) → W) (f : Fin n → ℝ) : W :=
  (Complex.I * (K * lean y S f : ℝ)) • lean x A f + (Complex.I * (K * lean x (lean y S) f : ℝ)) • A f + lean x (lean y A) f

theorem slow_slope (K : ℝ) {S : (Fin n → ℝ) → ℝ} {A : (Fin n → ℝ) → W} (sS : ContDiff ℝ 2 S) (sA : ContDiff ℝ 2 A) (y x : Fin n) : Slope (along x) (slow K S y A) (slow' K S y x A) := fun f => by
  have a := (((lean_slope (lean_smooth (m := 1) sS y) x f).const_mul K).ofReal_comp).const_mul Complex.I
  have := (a.smul (lean_slope (sA.of_le one_le_two) x f)).add (lean_slope (lean_smooth (m := 1) sA y) x f)
  simpa only [zero_smul, add_zero] using this

theorem slow₂_le {K : ℝ} (K1 : 1 ≤ K) (S : (Fin n → ℝ) → ℝ) (A : (Fin n → ℝ) → W) (y x : Fin n) (f : Fin n → ℝ) : ‖(Complex.I * (K * lean x S f : ℝ)) • slow K S y A f + slow' K S y x A f‖ ≤ K ^ 2 * rough₂ S A y x f := by
  have K0 : 0 ≤ K := by linarith
  have KK : K ≤ K ^ 2 := by nlinarith
  have i : ∀ (r : ℝ) (v : W), ‖(Complex.I * (K * r : ℝ)) • v‖ = K * (|r| * ‖v‖) := fun r v => by
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg K0, mul_assoc]
  have a := mul_le_mul_of_nonneg_left (slow_le K1 S A y f) (abs_nonneg (lean x S f))
  have a' := mul_le_mul_of_nonneg_left a K0
  have b := (norm_add_le ((Complex.I * (K * lean y S f : ℝ)) • lean x A f + (Complex.I * (K * lean x (lean y S) f : ℝ)) • A f) (lean x (lean y A) f)).trans (add_le_add_right (norm_add_le _ _) _)
  have c := norm_add_le ((Complex.I * (K * lean x S f : ℝ)) • slow K S y A f) (slow' K S y x A f)
  rw [i] at c
  rw [i, i] at b
  have n1 := mul_le_mul_of_nonneg_right KK (mul_nonneg (abs_nonneg (lean y S f)) (norm_nonneg (lean x A f)))
  have n2 := mul_le_mul_of_nonneg_right KK (mul_nonneg (abs_nonneg (lean x (lean y S) f)) (norm_nonneg (A f)))
  have n3 := le_mul_of_one_le_left (norm_nonneg (lean x (lean y A) f)) (K1.trans KK)
  refine c.trans ((add_le_add a' b).trans ?_)
  rw [rough₂, rough₁]
  linarith
end

section
variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The bounds of the slopes of a start together: `i = 0` belongs to the slope in the size. -/
noncomputable def rough (S : (Fin n → ℝ) → ℝ) (A A₁ : (Fin n → ℝ) → W) (x : Fin n) (i : Fin (n + 1)) (f : Fin n → ℝ) : ℝ := Fin.cases (rough₁ S A₁ x f) (fun y => rough₂ S A y x f) i

theorem rough_cont {S : (Fin n → ℝ) → ℝ} {A A₁ : (Fin n → ℝ) → W} (sS : ContDiff ℝ 2 S) (sA : ContDiff ℝ 2 A) (sA₁ : ContDiff ℝ 1 A₁) (x : Fin n) (i : Fin (n + 1)) : Continuous (rough S A A₁ x i) := by
  have cS := fun x => (lean_smooth (m := 1) sS x).continuous
  have cA := fun x => (lean_smooth (m := 1) sA x).continuous
  have cS' := fun x y => (lean_smooth (m := 0) (lean_smooth (m := 1) sS y) x).continuous
  have cA' := fun x y => (lean_smooth (m := 0) (lean_smooth (m := 1) sA y) x).continuous
  have cA₁ := fun x => (lean_smooth (m := 0) sA₁ x).continuous
  have c := sA.continuous
  have c₁ := sA₁.continuous
  refine Fin.cases ?_ (fun y => ?_) i
  · exact (((cS x).abs).mul c₁.norm).add (cA₁ x).norm
  · exact (((cS x).abs.mul (((cS y).abs.mul c.norm).add (cA y).norm)).add (((cS' x y).abs.mul c.norm).add ((cS y).abs.mul (cA x).norm))).add (cA' x y).norm

/-- The fields larger than `R₀`. -/
def wide (n : ℕ) (R₀ : ℝ) : Set (Fin n → ℝ) := {f | R₀ ^ 2 < ∑ x, f x ^ 2}

theorem wide_open (R₀ : ℝ) : IsOpen (wide n R₀) := isOpen_lt continuous_const (by fun_prop)

/-- Outside a ball the field is large. -/
theorem wide_out {R₀ : ℝ} {f : Fin n → ℝ} (hf : f ∉ Metric.closedBall 0 |R₀|) : f ∈ wide n R₀ := by
  have h := Fieldflow.large (abs_nonneg R₀) hf
  have := (Real.lt_sqrt (abs_nonneg R₀)).mp h
  rwa [sq_abs] at this

theorem lean_zero {R₀ : ℝ} {A : (Fin n → ℝ) → W} (sA : ContDiff ℝ 1 A) (z : ∀ f ∈ wide n R₀, A f = 0) (x : Fin n) : ∀ f ∈ wide n R₀, lean x A f = 0 := fun f hf =>
  Fieldenergy.slope_out (lean_slope sA x f) (Filter.eventually_of_mem ((wide_open R₀).mem_nhds hf) z)

theorem rough_zero {R₀ : ℝ} {S : (Fin n → ℝ) → ℝ} {A A₁ : (Fin n → ℝ) → W} (sA : ContDiff ℝ 2 A) (sA₁ : ContDiff ℝ 1 A₁) (z : ∀ f ∈ wide n R₀, A f = 0) (z₁ : ∀ f ∈ wide n R₀, A₁ f = 0) (x : Fin n) (i : Fin (n + 1)) : ∀ f ∈ wide n R₀, rough S A A₁ x i f = 0 := fun f hf => by
  have a := fun x => lean_zero (sA.of_le one_le_two) z x
  have a' := fun y => lean_zero (lean_smooth (m := 1) sA y) (a y) x f hf
  have a₁ := lean_zero sA₁ z₁ x f hf
  refine Fin.cases ?_ (fun y => ?_) i
  · show rough₁ S A₁ x f = 0
    simp [rough₁, z₁ f hf, a₁]
  · show rough₂ S A y x f = 0
    simp [rough₂, z f hf, a x f hf, a y f hf, a' y]

variable {K a₀ : ℝ} {S : (Fin n → ℝ) → ℝ} {A A₁ : (Fin n → ℝ) → W} {Ψ : (Fin (n + 1) → ℝ) → W} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W}

/-- **The second slopes of a state at the start,** where one of them is along the field. -/
theorem start_rough (K1 : 1 ≤ K) (sS : ContDiff ℝ 2 S) (sA : ContDiff ℝ 2 A) (sA₁ : ContDiff ℝ 1 A₁) (t : Two Ψ Ψ₁ Ψ₂) (d₀ : ∀ f, Ψ (join a₀ f) = fast K S A f) (d₁ : ∀ f, Ψ₁ 0 (join a₀ f) = (Complex.I * K) • fast K S A₁ f) (x : Fin n) (i : Fin (n + 1)) (f : Fin n → ℝ) :
    ‖Ψ₂ i x.succ (join a₀ f)‖ ≤ K ^ 2 * rough S A A₁ x i f := by
  have K0 : 0 ≤ K := by linarith
  have sS1 := sS.of_le one_le_two
  have sl : ∀ {g g' : (Fin (n + 1) → ℝ) → W} (x : Fin n), Slope (along x.succ) g g' → Slope (along x) (fun f => g (join a₀ f)) fun f => g' (join a₀ f) := fun x d f => by
    have := d (join a₀ f)
    simpa only [join_place] using this
  refine Fin.cases ?_ (fun y => ?_) i
  · have h1 := sl x (t.slope₁ 0 x.succ) f
    simp only [d₁] at h1
    have h2 := (fast_slope K sS1 (lean_slope sA₁ x) f).const_smul (Complex.I * (K : ℂ))
    have e : Ψ₂ 0 x.succ (join a₀ f) = (Complex.I * (K : ℂ)) • fast K S (slow K S x A₁) f := h1.unique h2
    rw [e, norm_smul, fast_norm, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg K0, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (slow_le K1 S A₁ x f) K0
  · have first : ∀ f, Ψ₁ y.succ (join a₀ f) = fast K S (slow K S y A) f := fun f => by
      have h1 := sl y (t.slope y.succ) f
      simp only [d₀] at h1
      exact h1.unique (fast_slope K sS1 (lean_slope (sA.of_le one_le_two) y) f)
    have h1 := sl x (t.slope₁ y.succ x.succ) f
    simp only [first] at h1
    rw [h1.unique (fast_slope K sS1 (slow_slope K sS sA y x) f), fast_norm]
    exact slow₂_le K1 S A y x f

/-- **The momenta of these starts have a bound that does not depend on `K`.** The start is `exp (i K S) A` with the slope `i K exp (i K S) A₁` in the size. `S` is a real function, `A` and `A₁` are zero for large fields, and one of them is not zero everywhere. -/
theorem good_start {R₀ : ℝ} (sS : ContDiff ℝ 2 S) (sA : ContDiff ℝ 2 A) (sA₁ : ContDiff ℝ 1 A₁) (z : ∀ f, R₀ ^ 2 < ∑ x, f x ^ 2 → A f = 0) (z₁ : ∀ f, R₀ ^ 2 < ∑ x, f x ^ 2 → A₁ f = 0) (some : ∃ f, A f ≠ 0 ∨ A₁ f ≠ 0) :
    ∃ P : ℝ, ∀ {K a₀ : ℝ}, 1 ≤ K → ∀ {Ψ : (Fin (n + 1) → ℝ) → W} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W}, Two Ψ Ψ₁ Ψ₂ →
      (∀ f, Ψ (join a₀ f) = fast K S A f) → (∀ f, Ψ₁ 0 (join a₀ f) = (Complex.I * K) • fast K S A₁ f) → Fieldflow.Starts K a₀ R₀ P Ψ Ψ₁ Ψ₂ := by
  have kc : IsCompact (Metric.closedBall (0 : Fin n → ℝ) |R₀|) := isCompact_closedBall _ _
  have add : ∀ {g : (Fin n → ℝ) → ℝ}, Continuous g → (∀ f ∈ wide n R₀, g f = 0) → Integrable g := fun c z => c.integrable_of_hasCompactSupport (HasCompactSupport.intro kc fun f hf => z f (wide_out hf))
  have cA := sA.continuous
  have cA₁ := sA₁.continuous
  have cg : Continuous fun f => ‖A₁ f‖ ^ 2 + ‖A f‖ ^ 2 := by fun_prop
  have zg : ∀ f ∈ wide n R₀, ‖A₁ f‖ ^ 2 + ‖A f‖ ^ 2 = 0 := fun f hf => by rw [z f hf, z₁ f hf]; simp
  have Ig := add cg zg
  obtain ⟨G, hG⟩ : ∃ G, G = ∫ f, (‖A₁ f‖ ^ 2 + ‖A f‖ ^ 2) := ⟨_, rfl⟩
  have G0 : 0 < G := by
    rw [hG]
    obtain ⟨f, hf⟩ := some
    refine cg.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.intro kc fun f hf => zg f (wide_out hf)) (fun f => by positivity) (x := f) ?_
    rcases hf with h | h
    · have := norm_pos_iff.mpr h; positivity
    · have := norm_pos_iff.mpr h; positivity
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ x : Fin n, ∫ f, ∑ i, rough S A A₁ x i f ^ 2 := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; exact Finset.sum_nonneg fun x _ => integral_nonneg fun f => Finset.sum_nonneg fun i _ => sq_nonneg _
  have cr := fun x i => rough_cont sS sA sA₁ x i
  have zr := fun x i => rough_zero (R₀ := R₀) (S := S) sA sA₁ z z₁ x i
  refine ⟨√(D / G), fun {K a₀} K1 {Ψ Ψ₁ Ψ₂} t d₀ d₁ => ⟨fun f hf => ?_, ?_⟩⟩
  · rw [d₀, d₁, fast, fast, z f hf, z₁ f hf, smul_zero, smul_zero]; exact ⟨rfl, rfl⟩
  have K0 : 0 < K := by linarith
  have r := start_rough K1 sS sA sA₁ t d₀ d₁
  have c0 := t.cont
  have c1 := t.cont₁
  have c2 := t.cont₂
  have z0 : ∀ f ∈ wide n R₀, Ψ (join a₀ f) = 0 := fun f hf => by rw [d₀, fast, z f hf, smul_zero]
  have z1 : ∀ i, ∀ f ∈ wide n R₀, Ψ₁ i (join a₀ f) = 0 := fun i f hf => by
    refine Fin.cases (by rw [d₁, fast, z₁ f hf, smul_zero, smul_zero]) (fun x => ?_) i
    have sl : HasDerivAt (fun t : ℝ => Ψ (join a₀ (f + t • along x))) (Ψ₁ x.succ (join a₀ f)) 0 := by simpa only [join_place] using t.slope x.succ (join a₀ f)
    exact Fieldenergy.slope_out (g := fun f => Ψ (join a₀ f)) sl (Filter.eventually_of_mem ((wide_open R₀).mem_nhds hf) z0)
  have le : ∀ x i f, K⁻¹ ^ 4 * ‖Ψ₂ i x.succ (join a₀ f)‖ ^ 2 ≤ rough S A A₁ x i f ^ 2 := fun x i f => by
    have := pow_le_pow_left₀ (norm_nonneg _) (r x i f) 2
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ K⁻¹ ^ 4)
    refine this.trans (le_of_eq ?_)
    field_simp
  have left : ∑ x : Fin n, ∫ f : Fin n → ℝ, K⁻¹ ^ 4 * ∑ i, ‖Ψ₂ i x.succ (join a₀ f)‖ ^ 2 ≤ D := by
    rw [hD]
    refine Finset.sum_le_sum fun x _ => integral_mono ?_ ?_ fun f => ?_
    · refine add (by fun_prop) fun f hf => ?_
      have : ∀ i, ‖Ψ₂ i x.succ (join a₀ f)‖ ≤ 0 := fun i => by simpa only [zr x i f hf, mul_zero] using r x i f
      have : ∀ i, ‖Ψ₂ i x.succ (join a₀ f)‖ = 0 := fun i => le_antisymm (this i) (norm_nonneg _)
      simp [this]
    · refine add (continuous_finset_sum _ fun i _ => (cr x i).pow 2) fun f hf => ?_
      simp [zr x _ f hf]
    · beta_reduce
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => le x i f
  have right : G ≤ ∫ f : Fin n → ℝ, (K⁻¹ ^ 2 * ∑ i, ‖Ψ₁ i (join a₀ f)‖ ^ 2 + ‖Ψ (join a₀ f)‖ ^ 2) := by
    rw [hG]
    refine integral_mono Ig (add (by fun_prop) fun f hf => by simp [z0 f hf, z1 _ f hf]) fun f => ?_
    have h1 : ‖Ψ₁ 0 (join a₀ f)‖ ^ 2 ≤ ∑ i, ‖Ψ₁ i (join a₀ f)‖ ^ 2 := Finset.single_le_sum (f := fun i => ‖Ψ₁ i (join a₀ f)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ K⁻¹ ^ 2)
    have h3 : K⁻¹ ^ 2 * ‖Ψ₁ 0 (join a₀ f)‖ ^ 2 = ‖A₁ f‖ ^ 2 := by
      rw [d₁, norm_smul, fast_norm, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos K0]
      field_simp
    have h4 : ‖Ψ (join a₀ f)‖ = ‖A f‖ := by rw [d₀, fast_norm]
    beta_reduce
    rw [h4]
    linarith
  refine left.trans ?_
  rw [Real.sq_sqrt (div_nonneg D0 G0.le)]
  calc D = D / G * G := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left right (div_nonneg D0 G0.le)

/-- **For each `K` there are many states to which the theorem on all states applies.** Take any real function `S` and any two functions `A` and `A₁` with values in the content, zero for fields larger than `R₀` and not both zero everywhere. Then there is one number `P` so that for each `K ≥ 1` there is a state with the start `exp (i K S) A` and the slope `i K exp (i K S) A₁` at the size `a₀`, and it satisfies the condition `Fieldflow.Starts` with `R₀` and `P`. This is the usual form of a universe that grows or shrinks. -/
theorem many_states [CompleteSpace W] {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (sV : ContDiff ℝ (2 * n + 2 : ℕ) V) (sE : ContDiff ℝ (2 * n + 2 : ℕ) E) (a₀ : ℝ) {R₀ : ℝ}
    (sS : ContDiff ℝ (2 * n + 2 : ℕ) S) (sA : ContDiff ℝ (2 * n + 2 : ℕ) A) (sA₁ : ContDiff ℝ (2 * n + 2 : ℕ) A₁) (z : ∀ f, R₀ ^ 2 < ∑ x, f x ^ 2 → A f = 0) (z₁ : ∀ f, R₀ ^ 2 < ∑ x, f x ^ 2 → A₁ f = 0) (some : ∃ f, A f ≠ 0 ∨ A₁ f ≠ 0) :
    ∃ P : ℝ, ∀ K : ℝ, 1 ≤ K → ∃ Ψ Ψ₁ Ψ₂, Strongweak.Solves univ K Everyfield.metric 0 0 0 0 V E Ψ Ψ₁ Ψ₂ ∧
      (∀ f, Ψ (join a₀ f) = Complex.exp (Complex.I * (K * S f : ℝ)) • A f ∧ Ψ₁ 0 (join a₀ f) = (Complex.I * K) • Complex.exp (Complex.I * (K * S f : ℝ)) • A₁ f) ∧ Fieldflow.Starts K a₀ R₀ P Ψ Ψ₁ Ψ₂ := by
  have two : ((2 : ℕ) : WithTop ℕ∞) ≤ ((2 * n + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_add_left 2 (2 * n)
  have one : ((1 : ℕ) : WithTop ℕ∞) ≤ ((2 * n + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 2)
  obtain ⟨P, hP⟩ := good_start (sS.of_le two) (sA.of_le two) (sA₁.of_le one) z z₁ some
  refine ⟨P, fun K K1 => ?_⟩
  have K0 : K ≠ 0 := by linarith
  obtain ⟨Ψ, Ψ₁, Ψ₂, s, st⟩ := every_start K0 sV sE a₀ (fast_smooth K sS sA) ((fast_smooth K sS sA₁).const_smul (Complex.I * (K : ℂ)))
  exact ⟨Ψ, Ψ₁, Ψ₂, s, st, hP K1 ((same_equation K0).mp s).1 (fun f => (st f).1) fun f => (st f).2⟩

/-- **The same for a fixed start.** The state is `φ₀` and its slope in the size is `K φ₁`. -/
theorem fixed_start [CompleteSpace W] {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (sV : ContDiff ℝ (2 * n + 2 : ℕ) V) (sE : ContDiff ℝ (2 * n + 2 : ℕ) E) (a₀ : ℝ) {R₀ : ℝ} {φ₀ φ₁ : (Fin n → ℝ) → W}
    (s₀ : ContDiff ℝ (2 * n + 2 : ℕ) φ₀) (s₁ : ContDiff ℝ (2 * n + 2 : ℕ) φ₁) (z : ∀ f, R₀ ^ 2 < ∑ x, f x ^ 2 → φ₀ f = 0) (z₁ : ∀ f, R₀ ^ 2 < ∑ x, f x ^ 2 → φ₁ f = 0) (some : ∃ f, φ₀ f ≠ 0 ∨ φ₁ f ≠ 0) :
    ∃ P : ℝ, ∀ K : ℝ, 1 ≤ K → ∃ Ψ Ψ₁ Ψ₂, Strongweak.Solves univ K Everyfield.metric 0 0 0 0 V E Ψ Ψ₁ Ψ₂ ∧
      (∀ f, Ψ (join a₀ f) = φ₀ f ∧ Ψ₁ 0 (join a₀ f) = (K : ℂ) • φ₁ f) ∧ Fieldflow.Starts K a₀ R₀ P Ψ Ψ₁ Ψ₂ := by
  obtain ⟨P, hP⟩ := many_states sV sE a₀ (R₀ := R₀) (S := fun _ => 0) (A := φ₀) (A₁ := fun f => (-Complex.I) • φ₁ f) contDiff_const s₀ (s₁.const_smul (-Complex.I)) z (fun f hf => by simp only [z₁ f hf, smul_zero]) (some.imp fun f h => h.imp id fun h => smul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) h)
  refine ⟨P, fun K K1 => ?_⟩
  obtain ⟨Ψ, Ψ₁, Ψ₂, s, st, good⟩ := hP K K1
  refine ⟨Ψ, Ψ₁, Ψ₂, s, fun f => ⟨?_, ?_⟩, good⟩
  · rw [(st f).1]; simp
  · rw [(st f).2, smul_smul, smul_smul]
    congr 1
    simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero]
    linear_combination (-(K : ℂ)) * Complex.I_sq
end

#print axioms two_sub
#print axioms gap_cont
#print axioms gap_sq
#print axioms gap_nonneg
#print axioms gap_place
#print axioms cone_in
#print axioms plain_firm
#print axioms cone_rate
#print axioms still_real
#print axioms tent_open
#print axioms tent_ball
#print axioms same
#print axioms two_local
#print axioms small_ball
#print axioms all_sizes
#print axioms mixed_smooth
#print axioms same_metric
#print axioms same_equation
#print axioms every_start
#print axioms only_one
#print axioms stays_inside
#print axioms lean_smooth
#print axioms lean_slope
#print axioms phase_norm
#print axioms fast_norm
#print axioms phase_smooth
#print axioms fast_smooth
#print axioms fast_slope
#print axioms slow_le
#print axioms slow_slope
#print axioms slow₂_le
#print axioms rough_cont
#print axioms wide_open
#print axioms wide_out
#print axioms lean_zero
#print axioms rough_zero
#print axioms start_rough
#print axioms good_start
#print axioms many_states
#print axioms fixed_start
end Fieldexists
