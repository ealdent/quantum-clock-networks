import Stands

/- How steeply a solution can depend on the amplitudes of the waves. -/
namespace Slopes
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs Fixed Smooth Level Stands
open scoped ContDiff

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {w : World n V} {C G : ℝ} {f v ρ : ℝ → Shape n → V}

/-- The disturbance of a slope: the energy of the shape pushes. -/
noncomputable def drive (w : World n V) (e : Shape n) (f ρ : ℝ → Shape n → V) (s : ℝ) (x : Shape n) : V :=
  dir e (ρ s) x + ((w.b₂ s : ℝ) : ℂ) • (((tilt w.U e x : ℝ) : ℂ) • f s x)

theorem dir_add {f g : Shape n → V} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (e x : Shape n) : dir e (fun x => f x + g x) x = dir e f x + dir e g x := by
  show fderiv ℝ (fun x => f x + g x) x e = _
  rw [show (fun x => f x + g x) = f + g from rfl, fderiv_add (hf.differentiable le_rfl x) (hg.differentiable le_rfl x)]; rfl

theorem dir_scale {f : Shape n → V} (hf : ContDiff ℝ 1 f) (c : ℂ) (e x : Shape n) : dir e (fun x => c • f x) x = c • dir e f x := by
  show fderiv ℝ (fun x => c • f x) x e = _
  rw [show (fun x => c • f x) = c • f from rfl, fderiv_const_smul (hf.differentiable le_rfl x)]; rfl

theorem dir_map (L : V →L[ℂ] V) {f : Shape n → V} (hf : ContDiff ℝ 1 f) (e x : Shape n) : dir e (fun x => L (f x)) x = L (dir e f x) := by
  have := ((L.restrictScalars ℝ).hasFDerivAt.comp x (hf.differentiable le_rfl x).hasFDerivAt).fderiv
  show fderiv ℝ (fun x => L (f x)) x e = _
  rw [show (fun x => L (f x)) = (L.restrictScalars ℝ) ∘ f from rfl, this]; rfl

theorem dir_shape (hU : ContDiff ℝ 1 w.U) {f : Shape n → V} (hf : ContDiff ℝ 1 f) (e x : Shape n) :
    dir e (fun x => ((w.U x : ℝ) : ℂ) • f x) x = ((w.U x : ℝ) : ℂ) • dir e f x + ((tilt w.U e x : ℝ) : ℂ) • f x := by
  have hc : ContDiff ℝ 1 fun x => ((w.U x : ℝ) : ℂ) • f x := factor (m := 1) (ofRealCLM.contDiff.comp hU) hf
  have u := (along hc e x).unique ((along hU e x).ofReal_comp.smul (along hf e x))
  simp only [zero_smul, add_zero] at u
  show fderiv ℝ (fun x => ((w.U x : ℝ) : ℂ) • f x) x e = _
  rw [u]; rfl

theorem one_of {f : Shape n → V} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ 1 f := hf.of_le (WithTop.coe_le_coe.mpr le_top)

theorem dir_push (hU : ContDiff ℝ ∞ w.U) {s : ℝ} (hf : ContDiff ℝ ∞ (f s)) (e x : Shape n) :
    dir e (w.push f s) x = w.push (fun s => dir e (f s)) s x + ((w.b₂ s : ℝ) : ℂ) • (((tilt w.U e x : ℝ) : ℂ) • f s x) := by
  have hU1 : ContDiff ℝ 1 w.U := hU.of_le (WithTop.coe_le_coe.mpr le_top)
  have h1 := (one_of (kin_top hf)).const_smul ((w.b₁ s : ℝ) : ℂ)
  have hs : ContDiff ℝ 1 fun x => ((w.U x : ℝ) : ℂ) • f s x := factor (m := 1) (ofRealCLM.contDiff.comp hU1) (one_of hf)
  have h2 := hs.const_smul ((w.b₂ s : ℝ) : ℂ)
  have hH : ContDiff ℝ 1 fun x => w.H (f s x) := (w.H.restrictScalars ℝ).contDiff.comp (one_of hf)
  have h3 := hH.const_smul ((w.b₃ s : ℝ) : ℂ)
  have e0 : w.push f s = fun x => (fun x => ((w.b₁ s : ℝ) : ℂ) • kin (f s) x + ((w.b₂ s : ℝ) : ℂ) • (((w.U x : ℝ) : ℂ) • f s x)) x + ((w.b₃ s : ℝ) : ℂ) • w.H (f s x) := by
    funext x; simp only [World.push]; push_cast; module
  rw [e0, dir_add (h1.add h2) h3, dir_add h1 h2, dir_scale (one_of (kin_top hf)), dir_scale hs, dir_scale hH, dir_shape hU1 (one_of hf), dir_map _ (one_of hf), dir_kin hf]
  simp only [World.push]; push_cast; module

/-- **A slope of a solution obeys the constraint, driven by the energy of the shape.** -/
theorem sloped (hU : ContDiff ℝ ∞ w.U) (a : w.Runs f v ρ) (hf : Sm f) (e : Shape n) : w.Runs (fun s => dir e (f s)) (fun s => dir e (v s)) (drive w e f ρ) := by
  obtain ⟨hv, hρ⟩ := all_smooth hU a hf
  have nf : Near f := fun A B h => (a.near A B h).imp fun _ c => ⟨c.1, fun s hs x hx => (c.2 s hs x hx).1⟩
  have nv : Near v := fun A B h => (a.near A B h).imp fun _ c => ⟨c.1, fun s hs x hx => (c.2 s hs x hx).2.2.1⟩
  have nρ : Near ρ := fun A B h => (a.near A B h).imp fun _ c => ⟨c.1, fun s hs x hx => (c.2 s hs x hx).2.2.2⟩
  have ht : ContDiff ℝ ∞ (tilt w.U e) := (hU.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have s1 := hf.dir e
  have s3 : Sm (drive w e f ρ) := (hρ.dir e).add ((size_fac (n := n) (pow_fac (1 / w.k ^ 2) (w.r - 2 * w.q))).smul ((shape_fac ht).smul hf))
  refine ⟨fun s h => s1.two h, s1.cont, s1.kin.cont, (hv.dir e).cont, s3.cont, fun A B h => ?_, fun s h x => ?_, fun s h x => ?_⟩
  · obtain ⟨C₁, h1, z1⟩ := nf A B h
    obtain ⟨C₂, h2, z2⟩ := nf.dir e A B h
    obtain ⟨C₃, h3, z3⟩ := (nf.dir e).kin A B h
    obtain ⟨C₄, h4, z4⟩ := nv.dir e A B h
    obtain ⟨C₅, h5, z5⟩ := nρ.dir e A B h
    refine ⟨C₁ ∪ C₂ ∪ C₃ ∪ C₄ ∪ C₅, (((h1.union h2).union h3).union h4).union h5, fun s hs x hx => ?_⟩
    simp only [Set.mem_union, not_or] at hx
    obtain ⟨⟨⟨⟨x1, x2⟩, x3⟩, x4⟩, x5⟩ := hx
    refine ⟨z2 s hs x x2, z3 s hs x x3, z4 s hs x x4, ?_⟩
    have k := z5 s hs x x5
    simp only [drive] at k ⊢; rw [k, z1 s hs x x1, smul_zero, smul_zero, add_zero]
  · refine (swap_dir hf a.df e h x).congr_deriv ?_
    exact dir_scale (one_of (hv.slice h)) _ e x
  · refine (swap_dir hv a.dv e h x).congr_deriv ?_
    have o1 := one_of (hf.slice h)
    have o2 := one_of ((push_sm hU hf).slice h)
    have o3 := one_of (hρ.slice h)
    have n0 : (fun x => -(((w.pace s : ℝ) : ℂ) • (f s x + w.push f s x + ρ s x))) = fun x => (-((w.pace s : ℝ) : ℂ)) • ((fun x => (fun x => f s x + w.push f s x) x + ρ s x) x) := by funext x; module
    rw [n0, dir_scale ((o1.add o2).add o3), dir_add (o1.add o2) o3, dir_add o1 o2, dir_push hU (hf.slice h), drive]
    module

/-- **The slopes grow no faster than those of the trial solution**, for every
    solution: like s^(r+1-q). -/
theorem slopes (T : Tame w C G) (a : w.Runs f v ρ) (hf : Sm f) {A m : ℝ} (Q : Quiet w C f ρ A m) :
    ∃ S M : ℝ, 1 ≤ S ∧ 0 ≤ M ∧ ∀ s, S ≤ s → ∀ j, ‖pack (dir (axis j) (f s))‖ ≤ M * s ^ (w.r + 1 - w.q) ∧ ‖pack (dir (axis j) (v s))‖ ≤ M * s ^ (w.r + 1 - w.q) := by
  obtain ⟨S₁, M₁, S11, M10, h1⟩ := stands T a hf Q
  have k0 := w.k0
  have A0 := Q.A0
  have m1 := Q.one
  have G0 := T.G0
  have pr : 0 < w.r + 1 - w.q := by have := w.slow; linarith
  obtain ⟨S₀, hS⟩ := eventually_atTop.mp (Holds.dip_small w)
  have big : ∀ s, max S₀ S₁ ≤ s → 1 ≤ s ∧ Holds.dip w s ≤ 1 / 2 ∧ S₁ ≤ s := fun s h =>
    ⟨S11.trans ((le_max_right _ _).trans h), hS s ((le_max_left _ _).trans h), (le_max_right _ _).trans h⟩
  have S1 : 1 ≤ max S₀ S₁ := S11.trans (le_max_right _ _)
  generalize max S₀ S₁ = S at S1 big
  have S0 : 0 < S := by linarith
  let K := A * M₁ + G * M₁ / w.k
  have K0 : 0 ≤ K := by simp only [K]; positivity
  let β := w.r + 1 - w.q
  have R := fun j => sloped T.smooth a hf (axis j)
  let N : Fin n → ℝ → ℝ := fun j s => Real.sqrt (Holds.size w (fun s => dir (axis j) (f s)) (fun s => dir (axis j) (v s)) s)
  have key : ∀ j t, S ≤ t → N j t ≤ Real.exp (2 * A / (m - 1) + 1 / 2) * (N j S + K / β) * t ^ β := fun j t ht => by
    have := Work.bound (R j) (A := 2 * A) (m := m) (μ := fun s => K * s ^ (w.r - w.q)) (R := fun s => K / β * s ^ β) m1 (by linarith) S1 (fun s h => (big s h).2.1) ht (fun s hs => ?_)
      (fun s hs => mul_nonneg K0 (Real.rpow_nonneg (by linarith [hs.1]) _)) fun s hs => ?_
    · refine this.trans ?_
      have t1 : 1 ≤ t ^ β := Real.one_le_rpow (S1.trans ht) pr.le
      have P : 0 ≤ K / β * S ^ β := mul_nonneg (div_nonneg K0 pr.le) (Real.rpow_nonneg S0.le _)
      have n0 : 0 ≤ N j S := Real.sqrt_nonneg _
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have := le_mul_of_one_le_right n0 t1
      show N j S + (K / β * t ^ β - K / β * S ^ β) ≤ _
      linarith
    · obtain ⟨s1, dip, sS⟩ := big s hs.1
      have s0 : 0 < s := by linarith
      have pc := pace_pos (w := w) s0
      have P : ∀ p : ℝ, 0 < s ^ p := fun p => Real.rpow_pos_of_pos s0 p
      have l := Holds.size_low (R j) s0 dip
      have e2 := Holds.norm_le_size (R j) s0 dip
      have z0 : 0 ≤ Holds.size w (fun s => dir (axis j) (f s)) (fun s => dir (axis j) (v s)) s := le_trans (by positivity) l
      have e1 : ‖pack (dir (axis j) (v s))‖ ≤ N j s := Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (by positivity)).trans l)
      change _ ≤ 2 * N j s at e2
      have n0 : 0 ≤ N j s := Real.sqrt_nonneg _
      obtain ⟨hv, hρ⟩ := all_smooth T.smooth a hf
      have cf := (a.good s0).1
      have cρ : HasCompactSupport (ρ s) := by
        obtain ⟨X, hX, z⟩ := a.near s s s0
        exact bounded hX fun x hx => (z s ⟨le_rfl, le_rfl⟩ x hx).2.2.2
      have hh : ‖pack (high w C (f s))‖ ≤ M₁ := (h1 s sS).1
      have fl : ‖pack (f s)‖ ≤ M₁ := (low_norm T.toFirm (hf.two s0) cf).trans hh
      have ds : ‖pack (drive w (axis j) f ρ s)‖ ≤ ‖pack (dir (axis j) (ρ s))‖ + w.b₂ s * (G * M₁) := by
        have b2 := (Holds.b_pos (w := w) s0).2.1
        have e : ‖pack (drive w (axis j) f ρ s) - pack (dir (axis j) (ρ s))‖ ≤ ‖((w.b₂ s * G : ℝ) : ℂ) • pack (high w C (f s))‖ := norm_mono fun x => by
          rw [sub_at, ((R j).good s0).2.2.2.1, pack_at (dir_cont (one_of (hρ.slice s0)) _) (dir_bounded cρ _), smul_at, pack_at (high_smooth (m := ⊤) T.toFirm (hf.slice s0)).continuous (high_bounded cf), drive, add_sub_cancel_left,
            high, norm_smul, norm_smul, norm_smul, norm_smul, norm_real, norm_real, norm_real, norm_real, Real.norm_of_nonneg b2, Real.norm_of_nonneg (mul_nonneg b2 G0), Real.norm_of_nonneg (by linarith [T.one x] : 0 ≤ w.U x + C)]
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (T.steep j x) (norm_nonneg (f s x))) b2
          rw [Real.norm_eq_abs]; linarith
        rw [norm_smul, norm_real, Real.norm_of_nonneg (mul_nonneg b2 G0)] at e
        have := mul_le_mul_of_nonneg_left hh (mul_nonneg b2 G0)
        have t := norm_add_le (pack (drive w (axis j) f ρ s) - pack (dir (axis j) (ρ s))) (pack (dir (axis j) (ρ s)))
        rw [sub_add_cancel] at t
        linarith
      have pb : w.pace s * w.b₂ s = 1 / w.k * s ^ (w.r - w.q) := by
        have : s ^ (w.r - w.q) = s ^ w.q * s ^ (w.r - 2 * w.q) := by rw [← Real.rpow_add s0]; ring_nf
        simp only [World.pace, World.b₂]; rw [this]; field_simp
      have sl := Q.slope s s1 j
      have wk : -(2 * w.pace s * (inner ℂ (pack (dir (axis j) (v s))) (pack (drive w (axis j) f ρ s))).re) ≤ 2 * N j s * (w.pace s * ‖pack (drive w (axis j) f ρ s)‖) := by
        have := (neg_le_abs _).trans ((abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (pack (dir (axis j) (v s))) (pack (drive w (axis j) f ρ s))))
        have := this.trans (mul_le_mul_of_nonneg_right e1 (norm_nonneg _))
        have := mul_le_mul_of_nonneg_left this pc.le
        linarith
      refine wk.trans ?_
      have small : w.pace s * ‖pack (drive w (axis j) f ρ s)‖ ≤ 2 * A * s ^ (-m) * N j s + K * s ^ (w.r - w.q) := by
        have x1 := mul_le_mul_of_nonneg_left ds pc.le
        have x2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add e2 fl) A0) (P (-m)).le
        have x3 : s ^ (-m) ≤ s ^ (w.r - w.q) := less s1 (by linarith)
        have x4 := mul_le_mul_of_nonneg_left x3 (mul_nonneg A0 M10)
        calc _ ≤ w.pace s * ‖pack (dir (axis j) (ρ s))‖ + w.pace s * w.b₂ s * (G * M₁) := by linarith
          _ ≤ A * (2 * N j s + M₁) * s ^ (-m) + 1 / w.k * s ^ (w.r - w.q) * (G * M₁) := by rw [pb]; linarith
          _ ≤ _ := by
            have : K * s ^ (w.r - w.q) = A * M₁ * s ^ (w.r - w.q) + 1 / w.k * s ^ (w.r - w.q) * (G * M₁) := by simp only [K]; ring
            rw [this]; linarith
      have sq : Holds.size w (fun s => dir (axis j) (f s)) (fun s => dir (axis j) (v s)) s = N j s * N j s := (Real.mul_self_sqrt z0).symm
      have := mul_le_mul_of_nonneg_left small (by linarith : 0 ≤ 2 * N j s)
      refine this.trans (le_of_eq ?_)
      show _ = 2 * (2 * A * s ^ (-m)) * _ + 2 * (K * s ^ (w.r - w.q)) * N j s
      rw [sq]; ring
    · refine ((power β (by linarith [hs.1])).const_mul (K / β)).congr_deriv ?_
      have : β ≠ 0 := pr.ne'
      rw [show β - 1 = w.r - w.q by simp only [β]; ring]; field_simp
  let c := Real.exp (2 * A / (m - 1) + 1 / 2)
  let M := ∑ j, c * (N j S + K / β)
  have term : ∀ j, 0 ≤ c * (N j S + K / β) := fun j => mul_nonneg (Real.exp_pos _).le (add_nonneg (Real.sqrt_nonneg _) (div_nonneg K0 pr.le))
  refine ⟨S, 2 * M, S1, mul_nonneg two_pos.le (Finset.sum_nonneg fun j _ => term j), fun s hs j => ?_⟩
  obtain ⟨s1, dip, -⟩ := big s hs
  have s0 : 0 < s := by linarith
  have P : 0 < s ^ β := Real.rpow_pos_of_pos s0 _
  have l := Holds.size_low (R j) s0 dip
  have e2 := Holds.norm_le_size (R j) s0 dip
  have e1 : ‖pack (dir (axis j) (v s))‖ ≤ N j s := Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (by positivity)).trans l)
  have le : N j s ≤ M * s ^ β := (key j s hs).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun j => c * (N j S + K / β)) (fun j _ => term j) (Finset.mem_univ j)) P.le)
  have n0 : 0 ≤ N j s := Real.sqrt_nonneg _
  change _ ≤ 2 * N j s at e2
  exact ⟨by linarith, by linarith⟩

#print axioms dir_push
#print axioms sloped
#print axioms slopes
end Slopes
