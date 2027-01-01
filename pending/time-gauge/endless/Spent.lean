import Sea
import Regardless

/- The energy of infinitely many waves along any solution of the constraint. The
   expansion uses it up: divided by the energy of the background and added up
   over the whole expansion, it stays finite. -/
namespace Spent
open Filter Topology Complex Quiet Crowd Entry Ahead Matter Toll Endless Sea

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The product of two states, if one side can be moved to the other. -/
theorem pair {u v a c : ℝ → F} {u' v' : F} {s : ℝ} (du : HasDerivAt u u' s) (dv : HasDerivAt v v' s) (cc : ContinuousAt c s)
    (sym : ∀ t, inner ℂ (a s) (v t) = inner ℂ (u s) (c t)) : HasDerivAt (fun t => inner ℂ (u t) (c t)) (inner ℂ u' (c s) + inner ℂ (a s) v') s := by
  have e : (fun t => inner ℂ (u t) (c t)) = fun t => inner ℂ (u t - u s) (c t) + inner ℂ (a s) (v t) := by
    funext t; rw [sym, inner_sub_left]; abel
  rw [e]
  refine HasDerivAt.add ?_ (((hasDerivAt_const s (a s)).inner ℂ dv).congr_deriv (by simp))
  rw [hasDerivAt_iff_tendsto_slope]
  have sl := hasDerivAt_iff_tendsto_slope.mp du
  have t : Tendsto (fun t => inner ℂ (slope u s t) (c t)) (𝓝[≠] s) (𝓝 (inner ℂ u' (c s))) := sl.inner (cc.tendsto.mono_left nhdsWithin_le_nhds)
  refine t.congr fun t => ?_
  rw [slope_def_module, slope_def_module, sub_self, inner_zero_left, sub_zero]
  rw [show ((t - s)⁻¹ • (u t - u s) : F) = (((t - s)⁻¹ : ℝ) : ℂ) • (u t - u s) from (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _), inner_smul_left, conj_ofReal, real_smul]

section one
variable {h p : Module.End ℂ F} {α β : ℝ} {z : ℂ} {C : F →L[ℂ] F}

/-- A quantity of the matter commutes with the energy of a wave. -/
theorem act_of (ch : Commute (C : F →ₗ[ℂ] F) h) (cp : Commute (C : F →ₗ[ℂ] F) p) (x : F) : C (act h p α β z x) = act h p α β z (C x) := by
  have c : Commute (C : F →ₗ[ℂ] F) (act h p α β z) := by
    unfold act
    exact (((cp.pow_right 2).smul_right _).add_right ((ch.pow_right 2).smul_right _)).sub_right ((Commute.one_right _).smul_right _)
  exact LinearMap.congr_fun c.eq x

/-- The energy of a wave, seen with a quantity of the matter, is not larger than the energy itself. -/
theorem act_seen (w : Wave h p) (α0 : 0 ≤ α) (β0 : 0 ≤ β) (σ0 : 0 ≤ share α β z) (ch : Commute (C : F →ₗ[ℂ] F) h) (cp : Commute (C : F →ₗ[ℂ] F) p) (x : F) :
    ‖inner ℂ x (C (act h p α β z x))‖ ≤ ‖C‖ * (α * ‖p x‖ ^ 2 + β * ‖h x‖ ^ 2 + share α β z * ‖x‖ ^ 2) := by
  have e : act h p α β z x = ((α : ℝ) : ℂ) • p (p x) + ((β : ℝ) : ℂ) • h (h x) - ((share α β z : ℝ) : ℂ) • x := by simp [act, pow_two]
  have cp' : ∀ x, C (p x) = p (C x) := fun x => LinearMap.congr_fun cp.eq x
  have ch' : ∀ x, C (h x) = h (C x) := fun x => LinearMap.congr_fun ch.eq x
  have b : ∀ u : F, ‖inner ℂ u (C u)‖ ≤ ‖C‖ * ‖u‖ ^ 2 := fun u => by
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖u‖ * ‖C u‖ ≤ ‖u‖ * (‖C‖ * ‖u‖) := mul_le_mul_of_nonneg_left (C.le_opNorm u) (norm_nonneg _)
      _ = _ := by ring
  rw [e, map_sub, map_add, map_smul, map_smul, map_smul, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, cp' (p x), ch' (h x), ← w.p_sym, ← w.h_sym]
  have r : ∀ (a : ℝ) (_ : 0 ≤ a) (u : F), ‖((a : ℝ) : ℂ) * inner ℂ u (C u)‖ ≤ a * (‖C‖ * ‖u‖ ^ 2) := fun a a0 u => by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg a0]; exact mul_le_mul_of_nonneg_left (b u) a0
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add (r α α0 _) (r β β0 _))) (r _ σ0 _)).trans (le_of_eq ?_))
  ring

/-- A wave in its bell curve has no energy above its mean, with any quantity of the matter. -/
theorem act_none (w : Wave h p) (z0 : 0 < z.re) {x : F} (b : Bell h p z x) (ch : Commute (C : F →ₗ[ℂ] F) h) (cp : Commute (C : F →ₗ[ℂ] F) p) :
    inner ℂ x (C (act h p α β z x)) = 0 := by
  have b' : Bell h p z (C x) := b.keep (T := (C : F →ₗ[ℂ] F)) ch cp
  rw [act_of ch cp, act_is w z0 b', inner_smul_right, off_mean w z0 b b', mul_zero]
end one

variable {w : Sky} {h p : ℕ → Module.End ℂ F} {H C : F →L[ℂ] F} {x y : ℝ → F} {o : ℕ}

/-- The energy of wave j, and of all waves together, seen with a quantity C of the matter. -/
noncomputable def seen (w : Sky) (h p : ℕ → Module.End ℂ F) (C : F →L[ℂ] F) (x : ℝ → F) (j : ℕ) (s : ℝ) : ℂ := inner ℂ (x s) (C (act (h j) (p j) (w.b₁ s) (w.β s j) (w.z j s) (x s)))
noncomputable def sea (w : Sky) (h p : ℕ → Module.End ℂ F) (C : F →L[ℂ] F) (x : ℝ → F) (s : ℝ) : ℂ := ∑' j, seen w h p C x j s
/-- How the expansion changes it. -/
noncomputable def fades (w : Sky) (h p : ℕ → Module.End ℂ F) (C : F →L[ℂ] F) (x : ℝ → F) (n : ℕ) (s : ℝ) : ℂ :=
  -∑ j ∈ Finset.range (n + 1), inner ℂ (x s) (C (act (h j) (p j) ((2 * w.q + 2) * w.b₁ s / s) ((2 * w.q - w.r) * w.β s j / s) (w.z j s) (x s)))
/-- The energy of the first n+1 waves with their means. -/
noncomputable def lively (w : Sky) (h p : ℕ → Module.End ℂ F) (x : ℝ → F) (n : ℕ) (s : ℝ) : ℝ := ∑ j ∈ Finset.range (n + 1), (w.b₁ s * ‖p j (x s)‖ ^ 2 + w.β s j * ‖h j (x s)‖ ^ 2)

/-- Only the waves that have entered count. -/
theorem sea_is (st : ∀ N, Stage h p H N) (so : ∀ N, Solves w h p H o N x y fun _ => 0) (hC : ∀ N, Of h p N C) {n : ℕ} (on : o ≤ n) {s : ℝ} (hs : s ∈ Set.Icc (w.S n) (w.S (n + 1))) :
    sea w h p C x s = ∑ j ∈ Finset.range (n + 1), seen w h p C x j s := by
  refine tsum_eq_sum fun j hj => ?_
  have nj : n + 1 ≤ j := by simpa using hj
  have sj : s ≤ w.S j := hs.2.trans (w.mono nj)
  have W := (st (j + 1)).waves.one j j.lt_succ_self
  have b := (so (j + 1)).enter j j.lt_succ_self (by omega) s ⟨(w.mono (Nat.zero_le n)).trans hs.1, sj⟩
  rw [seen, w.before j s sj]
  exact act_none W (w.z0 j _ le_rfl) b (hC (j + 1) j j.lt_succ_self).1 (hC (j + 1) j j.lt_succ_self).2

theorem full_is (n : ℕ) (s : ℝ) (x : F) : full w h p H (n + 1) s x = (∑ j ∈ Finset.range (n + 1), act (h j) (p j) (w.b₁ s) (w.β s j) (w.z j s) x) + ((w.b₃ s : ℝ) : ℂ) • H x := full_at _ _ _

theorem seen_cont (so : ∀ N, Solves w h p H o N x y fun _ => 0) (j : ℕ) : ContinuousOn (seen w h p C x j) (Set.Ici (w.S j)) := by
  have sub : Set.Ici (w.S j) ⊆ Set.Ici (w.S 0) := Set.Ici_subset_Ici.mpr (w.mono (Nat.zero_le j))
  have s0 : ∀ s ∈ Set.Ici (w.S j), 0 < s := fun s hs => Sky.late hs
  have cx := (so (j + 1)).cx.mono sub
  have c1 : ContinuousOn (fun s => ((w.b₁ s : ℝ) : ℂ)) (Set.Ici (w.S j)) := continuous_ofReal.comp_continuousOn fun s hs => (b₁_moves (s0 s hs)).continuousAt.continuousWithinAt
  have c2 : ContinuousOn (fun s => ((w.β s j : ℝ) : ℂ)) (Set.Ici (w.S j)) := continuous_ofReal.comp_continuousOn fun s hs => (β_moves (s0 s hs) j).continuousAt.continuousWithinAt
  have c3 : ContinuousOn (fun s => ((w.part j s : ℝ) : ℂ)) (Set.Ici (w.S j)) := continuous_ofReal.comp_continuousOn (Sky.part_cont j)
  exact cx.inner (C.continuous.comp_continuousOn (((c1.smul (((so (j + 1)).cp j j.lt_succ_self).mono sub)).add (c2.smul (((so (j + 1)).ch j j.lt_succ_self).mono sub))).sub (c3.smul cx)))

theorem sea_cont (st : ∀ N, Stage h p H N) (so : ∀ N, Solves w h p H o N x y fun _ => 0) (hC : ∀ N, Of h p N C) {n : ℕ} (on : o ≤ n) : ContinuousOn (sea w h p C x) (Set.Icc (w.S n) (w.S (n + 1))) := by
  refine ContinuousOn.congr (f := fun s => ∑ j ∈ Finset.range (n + 1), seen w h p C x j s) (continuousOn_finset_sum _ fun j hj => ?_) fun s hs => sea_is st so hC on hs
  exact (seen_cont so j).mono fun s hs => (w.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans hs.1

/-- How the energy of one wave changes along a solution. -/
theorem seen_moves (st : ∀ N, Stage h p H N) (so : ∀ N, Solves w h p H o N x y fun _ => 0) (hC : ∀ N, Of h p N C) {j : ℕ} {s : ℝ} {v : F} (hs : w.S j < s) (d : HasDerivAt x v s) :
    HasDerivAt (seen w h p C x j) (inner ℂ v (C (act (h j) (p j) (w.b₁ s) (w.β s j) (w.z j s) (x s))) + inner ℂ (act (h j) (p j) (w.b₁ s) (w.β s j) (w.z j s) (x s)) (C v)
      - inner ℂ (x s) (C (act (h j) (p j) ((2 * w.q + 2) * w.b₁ s / s) ((2 * w.q - w.r) * w.β s j / s) (w.z j s) (x s)))) s := by
  have s0 : 0 < s := Sky.late hs.le
  have W := (st (j + 1)).waves.one j j.lt_succ_self
  obtain ⟨ch, cp⟩ := hC (j + 1) j j.lt_succ_self
  have h2 : ∀ x, C ((h j ^ 2) x) = (h j ^ 2) (C x) := fun x => LinearMap.congr_fun (ch.pow_right 2).eq x
  have p2 : ∀ x, C ((p j ^ 2) x) = (p j ^ 2) (C x) := fun x => LinearMap.congr_fun (cp.pow_right 2).eq x
  have near : Set.Ici (w.S 0) ∈ 𝓝 s := Ici_mem_nhds ((w.mono (Nat.zero_le j)).trans_lt hs)
  have dC := Regardless.along C d
  have dh := pair (a := fun t => (h j ^ 2) (x t)) (c := fun t => C ((h j ^ 2) (x t))) d dC (C.continuous.continuousAt.comp (((so (j + 1)).ch j j.lt_succ_self).continuousAt near)) fun t => by
    show inner ℂ ((h j ^ 2) (x s)) (C (x t)) = inner ℂ (x s) (C ((h j ^ 2) (x t)))
    rw [h2, pow_sym W 2]
  have dp := pair (a := fun t => (p j ^ 2) (x t)) (c := fun t => C ((p j ^ 2) (x t))) d dC (C.continuous.continuousAt.comp (((so (j + 1)).cp j j.lt_succ_self).continuousAt near)) fun t => by
    show inner ℂ ((p j ^ 2) (x s)) (C (x t)) = inner ℂ (x s) (C ((p j ^ 2) (x t)))
    rw [p2]; simp only [pow_two, Module.End.mul_apply]; rw [W.p_sym, W.p_sym]
  have d1 := d.inner ℂ dC
  have eq : seen w h p C x j = fun s => ((w.b₁ s : ℝ) : ℂ) * inner ℂ (x s) (C ((p j ^ 2) (x s))) + ((w.β s j : ℝ) : ℂ) * inner ℂ (x s) (C ((h j ^ 2) (x s))) - ((w.part j s : ℝ) : ℂ) * inner ℂ (x s) (C (x s)) := by
    funext t
    rw [seen, act_at, map_sub, map_add, map_smul, map_smul, map_smul, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]; rfl
  rw [eq]
  refine ((((lift (b₁_moves (w := w) s0)).mul dp).add ((lift (β_moves (w := w) s0 j)).mul dh)).sub ((lift (Sky.part_moves hs)).mul d1)).congr_deriv ?_
  rw [act_at, act_at, show share ((2 * w.q + 2) * w.b₁ s / s) ((2 * w.q - w.r) * w.β s j / s) (w.z j s) = w.loss j s from rfl, show share (w.b₁ s) (w.β s j) (w.z j s) = w.part j s from rfl]
  simp only [map_sub, map_add, map_smul, inner_sub_right, inner_add_right, inner_sub_left, inner_add_left, inner_smul_right, inner_smul_left, conj_ofReal]
  push_cast
  ring

/-- **The law for infinitely many waves**, between two entries. -/
theorem moves (st : ∀ N, Stage h p H N) (so : ∀ N, Solves w h p H o N x y fun _ => 0) (hC : ∀ N, Of h p N C) {ν : ℝ} (e : ∀ x, H (C x) - C (H x) = (ν : ℂ) • C x)
    (σ : ℝ) (hσ : σ ^ 2 = 1) {n : ℕ} (on : o ≤ n) {s : ℝ} (hs : s ∈ Set.Ioo (w.S n) (w.S (n + 1))) :
    HasDerivAt (Regardless.part σ C H ν w.b₃ (sea w h p C x) x y) (σ * I * ((ν * (w.pace s * w.b₃ s / 2) : ℝ) : ℂ) * Regardless.part σ C H ν w.b₃ (sea w h p C x) x y s
      + Regardless.off σ C H ν (w.pace s) (w.b₃ s) (-2 * w.q * w.b₃ s / s) (sea w h p C x s) (fades w h p C x n s) x y s) s := by
  have s0 : 0 < s := Sky.late hs.1.le
  have hx := (so (n + 1)).dx n n.lt_succ_self s hs
  have hy := (so (n + 1)).dy n n.lt_succ_self s hs
  have W := (st (n + 1)).waves
  set L := ∑ j ∈ Finset.range (n + 1), act (h j) (p j) (w.b₁ s) (w.β s j) (w.z j s) (x s) with hL
  have hy' : HasDerivAt y (-(((w.pace s : ℝ) : ℂ) • (x s + L + ((w.b₃ s : ℝ) : ℂ) • H (x s)))) s := by
    refine hy.congr_deriv ?_
    rw [full_is, ← hL, add_zero, add_assoc]
  have at1 : sea w h p C x s = inner ℂ (x s) (C L) := by
    rw [sea_is st so hC on ⟨hs.1.le, hs.2.le⟩, hL, map_sum, inner_sum]; rfl
  have at2 : inner ℂ L (C (x s)) = inner ℂ (x s) (C L) := by
    rw [hL, map_sum, inner_sum, sum_inner]
    refine Finset.sum_congr rfl fun j hj => ?_
    have jn := Finset.mem_range.mp hj
    rw [act_sym (W.one j jn), act_of (hC (n + 1) j jn).1 (hC (n + 1) j jn).2]
  refine Regardless.law σ hσ hx hy' (b₃_moves s0) (st 0).sym e at1 at2 ?_
  have ev : sea w h p C x =ᶠ[𝓝 s] fun s => ∑ j ∈ Finset.range (n + 1), seen w h p C x j s := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact sea_is st so hC on ⟨ht.1.le, ht.2.le⟩
  refine HasDerivAt.congr_of_eventuallyEq ?_ ev
  refine (HasDerivAt.fun_sum fun j hj => seen_moves st so hC (inside hs (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) hx).congr_deriv ?_
  rw [Finset.sum_sub_distrib, fades, sub_eq_add_neg, Finset.sum_add_distrib, hL, map_sum, inner_sum, sum_inner, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 2
  · exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_left, conj_ofReal]
  · exact Finset.sum_congr rfl fun j _ => by rw [map_smul, inner_smul_right]

/-- The energy of the waves and its change are bounded by the energy with the means. -/
theorem sea_le (st : ∀ N, Stage h p H N) (so : ∀ N, Solves w h p H o N x y fun _ => 0) (hC : ∀ N, Of h p N C) {n : ℕ} (on : o ≤ n) {s : ℝ} (hs : s ∈ Set.Icc (w.S n) (w.S (n + 1))) :
    ‖sea w h p C x s‖ ≤ ‖C‖ * (lively w h p x n s + bars w n s * ‖x s‖ ^ 2) := by
  have s0 : 0 < s := Sky.late hs.1
  rw [sea_is st so hC on hs, lively, bars, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have jn := Finset.mem_range.mp hj
  have l : w.S j ≤ s := (w.mono (Nat.lt_succ_iff.mp jn)).trans hs.1
  refine (act_seen ((st (n + 1)).waves.one j jn) (Sky.b_pos s0).1 (Sky.β_pos s0 j) (Sky.part_nonneg l) (hC (n + 1) j jn).1 (hC (n + 1) j jn).2 _).trans ?_
  gcongr
  exact Sky.part_le l

theorem fades_le (st : ∀ N, Stage h p H N) (hC : ∀ N, Of h p N C) {n : ℕ} {s : ℝ} (hs : w.S n ≤ s) :
    ‖fades w h p C x n s‖ ≤ ‖C‖ * ((2 * w.q + 2) / s * (lively w h p x n s + bars w n s * ‖x s‖ ^ 2)) := by
  have s0 : 0 < s := Sky.late hs
  have q0 := Sky.q0 (w := w)
  have γ := Sky.γ0 (w := w)
  have r0 := w.r0
  have b1 := (Sky.b_pos (w := w) s0).1
  rw [fades, norm_neg, lively, bars, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have jn := Finset.mem_range.mp hj
  have l : w.S j ≤ s := (w.mono (Nat.lt_succ_iff.mp jn)).trans hs
  have β' := Sky.β_pos (w := w) s0 j
  have α1 : 0 ≤ (2 * w.q + 2) * w.b₁ s / s := by positivity
  have β1 : 0 ≤ (2 * w.q - w.r) * w.β s j / s := by positivity
  refine (act_seen ((st (n + 1)).waves.one j jn) α1 β1 (share_nonneg α1 β1 (w.z0 j s l)) (hC (n + 1) j jn).1 (hC (n + 1) j jn).2 _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have lo : share ((2 * w.q + 2) * w.b₁ s / s) ((2 * w.q - w.r) * w.β s j / s) (w.z j s) ≤ (2 * w.q + 2) / s * bar w j s :=
    (Sky.loss_bounds l).2.trans (by gcongr; exact Sky.part_le l)
  have i1 := mul_le_mul_of_nonneg_right lo (sq_nonneg ‖x s‖)
  have i2 : (2 * w.q - w.r) * w.β s j / s * ‖h j (x s)‖ ^ 2 ≤ (2 * w.q + 2) * w.β s j / s * ‖h j (x s)‖ ^ 2 := by gcongr; linarith
  calc _ ≤ (2 * w.q + 2) * w.b₁ s / s * ‖p j (x s)‖ ^ 2 + (2 * w.q + 2) * w.β s j / s * ‖h j (x s)‖ ^ 2 + (2 * w.q + 2) / s * bar w j s * ‖x s‖ ^ 2 := by linarith
    _ = _ := by ring

/-- **The expansion uses the energy up.** -/
theorem fades_down (st : ∀ N, Stage h p H N) {n : ℕ} {s : ℝ} (hs : w.S n ≤ s) :
    (fades w h p (ContinuousLinearMap.id ℂ F) x n s).re ≤ -((2 * w.q - w.r) / s * lively w h p x n s) + (2 * w.q + 2) / s * bars w n s * ‖x s‖ ^ 2 := by
  have s0 : 0 < s := Sky.late hs
  have q0 := Sky.q0 (w := w)
  have γ := Sky.γ0 (w := w)
  have r0 := w.r0
  have b1 := (Sky.b_pos (w := w) s0).1
  rw [fades, neg_re, re_sum, lively, bars, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have jn := Finset.mem_range.mp hj
  have l : w.S j ≤ s := (w.mono (Nat.lt_succ_iff.mp jn)).trans hs
  rw [ContinuousLinearMap.id_apply, act_low ((st (n + 1)).waves.one j jn)]
  have lo : share ((2 * w.q + 2) * w.b₁ s / s) ((2 * w.q - w.r) * w.β s j / s) (w.z j s) ≤ (2 * w.q + 2) / s * bar w j s :=
    (Sky.loss_bounds l).2.trans (by gcongr; exact Sky.part_le l)
  have i1 := mul_le_mul_of_nonneg_right lo (sq_nonneg ‖x s‖)
  have i2 : (2 * w.q - w.r) * w.b₁ s / s * ‖p j (x s)‖ ^ 2 ≤ (2 * w.q + 2) * w.b₁ s / s * ‖p j (x s)‖ ^ 2 := by gcongr; linarith
  have e : (2 * w.q - w.r) / s * (w.b₁ s * ‖p j (x s)‖ ^ 2 + w.β s j * ‖h j (x s)‖ ^ 2) = (2 * w.q - w.r) * w.b₁ s / s * ‖p j (x s)‖ ^ 2 + (2 * w.q - w.r) * w.β s j / s * ‖h j (x s)‖ ^ 2 := by ring
  rw [e]
  linarith

#print axioms act_seen
#print axioms act_none
#print axioms moves
#print axioms sea_le
#print axioms fades_down
end Spent
