import Runs

/- The constraint of general relativity for gravitational waves and matter in an
   expanding universe, and its solutions as states. -/
namespace Equation
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **The constraint.** Ψ s x is the state of the matter at the size s of the
    universe and the amplitudes x of the waves. There is no time in it. D is
    whatever else acts on the matter: momenta that thin out, and the effect of
    the waves on the matter. -/
structure Solves (w : World n V) (D : ℝ → Shape n → V →L[ℂ] V) (Ψ Ψ' : ℝ → Shape n → V) : Prop where
  smooth : ∀ s, 0 < s → ContDiff ℝ 2 (Ψ s)
  cf : ContinuousOn (fun p : ℝ × Shape n => Ψ p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ)
  ck : ContinuousOn (fun p : ℝ × Shape n => kin (Ψ p.1) p.2) (Set.Ioi 0 ×ˢ Set.univ)
  cv : ContinuousOn (fun p : ℝ × Shape n => Ψ' p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ)
  near : ∀ a b : ℝ, 0 < a → ∃ C : Set (Shape n), IsCompact C ∧ ∀ s ∈ Set.Icc a b, ∀ x, x ∉ C → Ψ s x = 0 ∧ Ψ' s x = 0
  d1 : ∀ s, 0 < s → ∀ x, HasDerivAt (fun s => Ψ s x) (Ψ' s x) s
  d2 : ∀ s, 0 < s → ∀ x, HasDerivAt (fun s => Ψ' s x)
    (-((((w.k * s ^ w.q) ^ 2 : ℝ) : ℂ) • Ψ s x + ((w.c * s ^ (-2 : ℝ) : ℝ) : ℂ) • kin (Ψ s) x + ((s ^ w.r * w.U x : ℝ) : ℂ) • Ψ s x + w.H (Ψ s x) + D s x (Ψ s x))) s

variable (w : World n V)

/-- The square root of the pace. -/
noncomputable def root (s : ℝ) : ℝ := Real.sqrt w.k * s ^ (w.q / 2)

/-- The amplitude and its rate, with the common factor taken out. -/
noncomputable def amp (Ψ : ℝ → Shape n → V) (s : ℝ) (x : Shape n) : V := ((root w s : ℝ) : ℂ) • Ψ s x
noncomputable def mom (Ψ Ψ' : ℝ → Shape n → V) (s : ℝ) (x : Shape n) : V := (((root w s)⁻¹ : ℝ) : ℂ) • (Ψ' s x + ((w.q / 2 / s : ℝ) : ℂ) • Ψ s x)

/-- What the trial solution leaves out. -/
noncomputable def rest (D : ℝ → Shape n → V →L[ℂ] V) (Ψ : ℝ → Shape n → V) (s : ℝ) (x : Shape n) : V :=
  ((w.b₃ s : ℝ) : ℂ) • (D s x (amp w Ψ s x) + ((w.q / 2 / s * (w.q / 2 / s + 1 / s) : ℝ) : ℂ) • amp w Ψ s x)

variable {w} {D : ℝ → Shape n → V →L[ℂ] V} {Ψ Ψ' : ℝ → Shape n → V}

theorem root_pos {s : ℝ} (h : 0 < s) : 0 < root w s := mul_pos (Real.sqrt_pos.mpr w.k0) (Real.rpow_pos_of_pos h _)

theorem root_sq {s : ℝ} (h : 0 < s) : root w s ^ 2 = w.pace s := by
  have : s ^ w.q = s ^ (w.q / 2) * s ^ (w.q / 2) := by rw [← Real.rpow_add h]; ring_nf
  rw [root, World.pace, mul_pow, Real.sq_sqrt w.k0.le, this]; ring

theorem root_deriv {s : ℝ} (h : 0 < s) : HasDerivAt (root w) (w.q / 2 / s * root w s) s := by
  refine ((power (w.q / 2) h).const_mul (Real.sqrt w.k)).congr_deriv ?_
  rw [Real.rpow_sub_one h.ne', root]; ring

theorem kin_scale {f : Shape n → V} (hf : ContDiff ℝ 2 f) (z : ℂ) (x : Shape n) : kin (fun x => z • f x) x = z • kin f x := by
  have h0 : ∀ e : Shape n, dir e (fun _ : Shape n => (0 : V)) = fun _ => 0 := fun e => by funext x; simp [dir]
  have k0 : kin (fun _ : Shape n => (0 : V)) x = 0 := by simp only [kin, h0]; simp
  have := kin_add (f := fun _ => 0) contDiff_const hf z x
  simpa only [zero_add, k0] using this

theorem amp_deriv (a : Solves w D Ψ Ψ') {s : ℝ} (h : 0 < s) (x : Shape n) : HasDerivAt (fun s => amp w Ψ s x) (((w.pace s : ℝ) : ℂ) • mom w Ψ Ψ' s x) s := by
  refine ((root_deriv h).ofReal_comp.smul (a.d1 s h x)).congr_deriv ?_
  have r0 : ((root w s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (root_pos h).ne'
  have e : ((root w s : ℝ) : ℂ) ^ 2 * ((root w s : ℝ) : ℂ)⁻¹ = root w s := by field_simp
  rw [← root_sq h, mom]
  push_cast
  linear_combination (norm := module) (-e) • (Ψ' s x + ((w.q : ℂ) / 2 / s) • Ψ s x)

theorem mom_deriv (a : Solves w D Ψ Ψ') {s : ℝ} (h : 0 < s) (x : Shape n) :
    HasDerivAt (fun s => mom w Ψ Ψ' s x) (-(((w.pace s : ℝ) : ℂ) • (amp w Ψ s x + w.push (amp w Ψ) s x + rest w D Ψ s x))) s := by
  have r0 := root_pos (w := w) h
  have h1 : HasDerivAt (fun s => (((root w s)⁻¹ : ℝ) : ℂ)) ((-(w.q / 2 / s * root w s) / root w s ^ 2 : ℝ) : ℂ) s := ((root_deriv (w := w) h).inv r0.ne').ofReal_comp
  have h2 : HasDerivAt (fun s => ((w.q / 2 / s : ℝ) : ℂ) • Ψ s x) (((w.q / 2 / s : ℝ) : ℂ) • Ψ' s x + ((-(w.q / 2) / s ^ 2 : ℝ) : ℂ) • Ψ s x) s := by
    have := ((hasDerivAt_const s (w.q / 2)).div (hasDerivAt_id s) h.ne').congr_deriv (g' := -(w.q / 2) / s ^ 2) (by simp only [id]; ring)
    exact this.ofReal_comp.smul (a.d1 s h x)
  refine (h1.smul ((a.d2 s h x).add h2)).congr_deriv ?_
  have rc : ((root w s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr r0.ne'
  have sc : ((s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h.ne'
  have kn : ∀ x, kin (amp w Ψ s) x = ((root w s : ℝ) : ℂ) • kin (Ψ s) x := fun x => kin_scale (a.smooth s h) _ x
  have pp : w.k * s ^ w.q = root w s ^ 2 := (root_sq h).symm
  have p0 := Real.rpow_pos_of_pos h w.q
  have k0 := w.k0
  have B1 : w.b₁ s = w.c * s ^ (-2 : ℝ) / root w s ^ 4 := by
    have : s ^ (-2 * w.q - 2) * (s ^ w.q * s ^ w.q) = s ^ (-2 : ℝ) := by rw [← Real.rpow_add h, ← Real.rpow_add h]; ring_nf
    rw [show root w s ^ 4 = (root w s ^ 2) ^ 2 by ring, ← pp, World.b₁, ← this]; field_simp
  have B2 : w.b₂ s = s ^ w.r / root w s ^ 4 := by
    have : s ^ (w.r - 2 * w.q) * (s ^ w.q * s ^ w.q) = s ^ w.r := by rw [← Real.rpow_add h, ← Real.rpow_add h]; ring_nf
    rw [show root w s ^ 4 = (root w s ^ 2) ^ 2 by ring, ← pp, World.b₂, ← this]; field_simp
  have B3 : w.b₃ s = 1 / root w s ^ 4 := by
    have : s ^ (-2 * w.q) * (s ^ w.q * s ^ w.q) = 1 := by rw [← Real.rpow_add h, ← Real.rpow_add h]; rw [show -2 * w.q + (w.q + w.q) = 0 by ring, Real.rpow_zero]
    rw [show root w s ^ 4 = (root w s ^ 2) ^ 2 by ring, ← pp, World.b₃, eq_inv_of_mul_eq_one_left this]; field_simp
  simp only [World.push, rest, kn, amp, map_smul, B1, B2, B3, pp, ← root_sq h, Pi.add_apply]
  generalize root w s = ρ at rc ⊢
  generalize s ^ w.r = S₁
  generalize s ^ (-2 : ℝ) = S₂
  push_cast
  match_scalars <;> field_simp <;> ring

/-! ## Every solution is a state with a small disturbance -/

theorem rest_cont (hD : ContinuousOn (fun p : ℝ × Shape n => D p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ)) (a : Solves w D Ψ Ψ') :
    ContinuousOn (fun p : ℝ × Shape n => amp w Ψ p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) ∧ ContinuousOn (fun p : ℝ × Shape n => rest w D Ψ p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  have cr : ContinuousOn (fun p : ℝ × Shape n => ((root w p.1 : ℝ) : ℂ)) (Set.Ioi 0 ×ˢ Set.univ) := pull (continuousOn_const.mul pw)
  have ca : ContinuousOn (fun p : ℝ × Shape n => amp w Ψ p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) := cr.smul a.cf
  have b3 : ContinuousOn (fun p : ℝ × Shape n => ((w.b₃ p.1 : ℝ) : ℂ)) (Set.Ioi 0 ×ˢ Set.univ) := pull (continuousOn_const.mul pw)
  have ne : ∀ s ∈ Set.Ioi (0 : ℝ), s ≠ 0 := fun s h => ne_of_gt h
  have c1 : ContinuousOn (fun s : ℝ => w.q / 2 / s) (Set.Ioi 0) := continuousOn_const.div continuousOn_id ne
  have c2 : ContinuousOn (fun s : ℝ => 1 / s) (Set.Ioi 0) := continuousOn_const.div continuousOn_id ne
  have b4 : ContinuousOn (fun p : ℝ × Shape n => ((w.q / 2 / p.1 * (w.q / 2 / p.1 + 1 / p.1) : ℝ) : ℂ)) (Set.Ioi 0 ×ˢ Set.univ) := pull (g := fun s => w.q / 2 / s * (w.q / 2 / s + 1 / s)) (c1.mul (c1.add c2))
  exact ⟨ca, b3.smul ((hD.clm_apply ca).add (b4.smul ca))⟩

theorem runs (hD : ContinuousOn (fun p : ℝ × Shape n => D p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ)) (a : Solves w D Ψ Ψ') : w.Runs (amp w Ψ) (mom w Ψ Ψ') (rest w D Ψ) where
  smooth s h := (a.smooth s h).const_smul ((root w s : ℝ) : ℂ)
  cf := (rest_cont hD a).1
  ck := by
    have cr : ContinuousOn (fun p : ℝ × Shape n => ((root w p.1 : ℝ) : ℂ)) (Set.Ioi 0 ×ˢ Set.univ) := pull (continuousOn_const.mul pw)
    exact (cr.smul a.ck).congr fun p hp => kin_scale (a.smooth _ hp.1) _ _
  cv := by
    have cr : ContinuousOn (fun p : ℝ × Shape n => (((root w p.1)⁻¹ : ℝ) : ℂ)) (Set.Ioi 0 ×ˢ Set.univ) :=
      pull (g := fun s => (root w s)⁻¹) (ContinuousOn.inv₀ (continuousOn_const.mul pw) fun s h => (root_pos h).ne')
    have c1 : ContinuousOn (fun p : ℝ × Shape n => ((w.q / 2 / p.1 : ℝ) : ℂ)) (Set.Ioi 0 ×ˢ Set.univ) := pull (g := fun s => w.q / 2 / s) (continuousOn_const.div continuousOn_id fun s h => ne_of_gt h)
    exact cr.smul (a.cv.add (c1.smul a.cf))
  cr := (rest_cont hD a).2
  near A B h := by
    obtain ⟨C, hC, z⟩ := a.near A B h
    refine ⟨C, hC, fun s hs x hx => ?_⟩
    obtain ⟨z1, z2⟩ := z s hs x hx
    have k0 : kin (Ψ s) x = 0 := by
      have o : x ∉ tsupport (Ψ s) := fun k => hx ((closure_minimal (fun y hy => by
        by_contra m; exact hy (z s hs y m).1) hC.isClosed) k)
      have dir_out : ∀ {f : Shape n → V}, x ∉ tsupport f → ∀ e, dir e f x = 0 ∧ x ∉ tsupport (dir e f) := fun {f} h e => by
        have a : ∀ y, y ∉ tsupport f → fderiv ℝ f y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun k => hy (tsupport_fderiv_subset ℝ k)
        have s1 : tsupport (dir e f) ⊆ tsupport f := closure_minimal (fun y hy => by
          by_contra n; exact hy (by simp [dir, a y n])) (isClosed_tsupport f)
        exact ⟨by simp [dir, a x h], fun k => h (s1 k)⟩
      simp only [kin]; rw [neg_eq_zero]
      exact Finset.sum_eq_zero fun j _ => (dir_out (dir_out o _).2 _).1
    have a0 : amp w Ψ s x = 0 := by rw [amp, z1, smul_zero]
    refine ⟨a0, (kin_scale (a.smooth s (h.trans_le hs.1)) _ x).trans (by rw [k0, smul_zero]), ?_, ?_⟩
    · rw [mom, z1, z2, smul_zero, add_zero, smul_zero]
    · rw [rest, a0, map_zero, smul_zero, add_zero, smul_zero]
  df s h x := amp_deriv a h x
  dv s h x := mom_deriv a h x

/-- **The disturbance of a solution.** If D falls like s^(-p), then the
    disturbance times the pace falls like s^(-m), for m up to q + p and q + 2. -/
theorem rest_small (hD : ContinuousOn (fun p : ℝ × Shape n => D p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ)) {d p m : ℝ} (d0 : 0 ≤ d)
    (small : ∀ s, 1 ≤ s → ∀ x, ‖D s x‖ ≤ d * s ^ (-p)) (m1 : m ≤ w.q + p) (m2 : m ≤ w.q + 2) (a : Solves w D Ψ Ψ') {s : ℝ} (hs : 1 ≤ s) :
    w.pace s * ‖pack (rest w D Ψ s)‖ ≤ (d + w.q / 2 * (w.q / 2 + 1)) / w.k * ‖pack (amp w Ψ s)‖ * s ^ (-m) := by
  have s0 : 0 < s := by linarith
  have k0 := w.k0
  have q1 := w.q1
  have P : ∀ p : ℝ, 0 < s ^ p := fun p => Real.rpow_pos_of_pos s0 p
  have g := (runs hD a).good s0
  have pc : 0 < w.pace s := mul_pos k0 (P _)
  have b3 : 0 ≤ w.b₃ s := by have := P (-2 * w.q); simp only [World.b₃]; positivity
  let e := d * s ^ (-p) + w.q / 2 * (w.q / 2 + 1) * s ^ (-2 : ℝ)
  have q00 : 0 ≤ w.q := by linarith
  have q0 : 0 ≤ w.q / 2 * (w.q / 2 + 1) := by positivity
  have e0 : 0 ≤ e := add_nonneg (mul_nonneg d0 (P _).le) (mul_nonneg q0 (P _).le)
  have sq : w.q / 2 / s * (w.q / 2 / s + 1 / s) = w.q / 2 * (w.q / 2 + 1) * s ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; field_simp
  have n1 : ‖pack (rest w D Ψ s)‖ ≤ w.b₃ s * e * ‖pack (amp w Ψ s)‖ := by
    have := norm_mono (f := pack (rest w D Ψ s)) (g := ((w.b₃ s * e : ℝ) : ℂ) • pack (amp w Ψ s)) fun x => by
      rw [smul_at, g.2.2.2.1, g.2.1, norm_smul, norm_real, Real.norm_of_nonneg (mul_nonneg b3 e0), rest, norm_smul, norm_real, Real.norm_of_nonneg b3, mul_assoc, sq]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) b3
      rw [norm_smul, norm_real, Real.norm_of_nonneg (mul_nonneg q0 (P _).le)]
      simp only [e]; rw [add_mul]
      exact add_le_add (((D s x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (small s hs x) (norm_nonneg _))) le_rfl
    rwa [norm_smul, norm_real, Real.norm_of_nonneg (mul_nonneg b3 e0)] at this
  have y1 : s ^ (-w.q + -p) ≤ s ^ (-m) := less hs (by linarith)
  have y2 : s ^ (-w.q + -2) ≤ s ^ (-m) := less hs (by linarith)
  have eq : w.pace s * (w.b₃ s * e) = (d * s ^ (-w.q + -p) + w.q / 2 * (w.q / 2 + 1) * s ^ (-w.q + -2)) / w.k := by
    have : s ^ (-w.q) = s ^ w.q * s ^ (-2 * w.q) := by rw [← Real.rpow_add s0]; ring_nf
    rw [Real.rpow_add s0, Real.rpow_add s0, this]; simp only [e, World.pace, World.b₃]; field_simp
  calc _ ≤ w.pace s * (w.b₃ s * e * ‖pack (amp w Ψ s)‖) := mul_le_mul_of_nonneg_left n1 pc.le
    _ = (d * s ^ (-w.q + -p) + w.q / 2 * (w.q / 2 + 1) * s ^ (-w.q + -2)) / w.k * ‖pack (amp w Ψ s)‖ := by rw [← eq]; ring
    _ ≤ ((d + w.q / 2 * (w.q / 2 + 1)) * s ^ (-m)) / w.k * ‖pack (amp w Ψ s)‖ := by
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ k0.le) (norm_nonneg _)
        have := mul_le_mul_of_nonneg_left y1 d0
        have := mul_le_mul_of_nonneg_left y2 q0
        linarith
    _ = _ := by ring

#print axioms root_sq
#print axioms amp_deriv
#print axioms mom_deriv
#print axioms runs
#print axioms rest_small
end Equation
