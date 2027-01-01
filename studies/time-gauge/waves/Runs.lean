import Paths
import Stays
import Exact

/- Solutions of the constraint for gravitational waves and matter, as states
   that change with the size of the universe. -/
namespace Runs
open Filter Topology Complex MeasureTheory Packet Paths Exact

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- What a universe contains. The background energy is k² s^(2q). The waves have
    the kinetic energy c s^(-2) and the energy s^r U of their shape. The matter
    has the energy H. -/
structure World (n : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  (k q r c low : ℝ)
  (U : Shape n → ℝ)
  (H : V →L[ℂ] V)
  k0 : 0 < k
  r0 : 0 ≤ r
  c0 : 0 ≤ c
  fast : 2 * r + 1 < 3 * q
  slow : q < r + 1
  low0 : 0 ≤ low
  smooth : ContDiff ℝ 2 U
  above : ∀ x, -low ≤ U x
  sym : (H : V →ₗ[ℂ] V).IsSymmetric

variable (w : World n V)

/-- The pace of the common phase. -/
noncomputable def World.pace (s : ℝ) : ℝ := w.k * s ^ w.q
/-- How strongly the kinetic energy, the shape and the matter act. -/
noncomputable def World.b₁ (s : ℝ) : ℝ := w.c / w.k ^ 2 * s ^ (-2 * w.q - 2)
noncomputable def World.b₂ (s : ℝ) : ℝ := 1 / w.k ^ 2 * s ^ (w.r - 2 * w.q)
noncomputable def World.b₃ (s : ℝ) : ℝ := 1 / w.k ^ 2 * s ^ (-2 * w.q)

/-- What the energies make of a state. -/
noncomputable def World.push (f : ℝ → Shape n → V) (s : ℝ) (x : Shape n) : V :=
  ((w.b₁ s : ℝ) : ℂ) • kin (f s) x + ((w.b₂ s * w.U x : ℝ) : ℂ) • f s x + ((w.b₃ s : ℝ) : ℂ) • w.H (f s x)

/-- A state f with its rate v, which obeys the constraint up to a disturbance ρ. -/
structure World.Runs (f v ρ : ℝ → Shape n → V) : Prop where
  smooth : ∀ s, 0 < s → ContDiff ℝ 2 (f s)
  cf : ContinuousOn (fun p : ℝ × Shape n => f p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ)
  ck : ContinuousOn (fun p : ℝ × Shape n => kin (f p.1) p.2) (Set.Ioi 0 ×ˢ Set.univ)
  cv : ContinuousOn (fun p : ℝ × Shape n => v p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ)
  cr : ContinuousOn (fun p : ℝ × Shape n => ρ p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ)
  near : ∀ a b : ℝ, 0 < a → ∃ C : Set (Shape n), IsCompact C ∧ ∀ s ∈ Set.Icc a b, ∀ x, x ∉ C → f s x = 0 ∧ kin (f s) x = 0 ∧ v s x = 0 ∧ ρ s x = 0
  df : ∀ s, 0 < s → ∀ x, HasDerivAt (fun s => f s x) (((w.pace s : ℝ) : ℂ) • v s x) s
  dv : ∀ s, 0 < s → ∀ x, HasDerivAt (fun s => v s x) (-(((w.pace s : ℝ) : ℂ) • (f s x + w.push f s x + ρ s x))) s

variable {w}

theorem World.q1 : 1 / 3 < w.q := by have := w.fast; have := w.r0; linarith

theorem pw {p : ℝ} : ContinuousOn (fun s : ℝ => s ^ p) (Set.Ioi 0) := fun _ hs => (power p hs).continuousAt.continuousWithinAt

theorem pull {g : ℝ → ℝ} (h : ContinuousOn g (Set.Ioi 0)) : ContinuousOn (fun p : ℝ × Shape n => ((g p.1 : ℝ) : ℂ)) (Set.Ioi 0 ×ˢ Set.univ) :=
  continuous_ofReal.comp_continuousOn (h.comp continuousOn_fst fun _ hp => hp.1)

theorem kin_add {f g : Shape n → V} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (z : ℂ) (x : Shape n) : kin (fun x => f x + z • g x) x = kin f x + z • kin g x := by
  have d : ∀ {f g : Shape n → V}, ContDiff ℝ 1 f → ContDiff ℝ 1 g → ∀ e, dir e (fun x => f x + z • g x) = fun x => dir e f x + z • dir e g x := fun {f g} hf hg e => by
    funext x
    have h := ((hf.differentiable le_rfl x).hasFDerivAt.add ((hg.differentiable le_rfl x).hasFDerivAt.const_smul z)).fderiv
    show fderiv ℝ (fun x => f x + z • g x) x e = _
    rw [show (fun x => f x + z • g x) = f + z • g from rfl, h]; rfl
  simp only [kin]
  rw [Finset.sum_congr rfl fun j _ => by rw [d (hf.of_le (by norm_num)) (hg.of_le (by norm_num)), d (dir_smooth hf _) (dir_smooth hg _)], Finset.sum_add_distrib, ← Finset.smul_sum]
  module

/-- **Solutions can be added**, and so can their disturbances. -/
theorem World.Runs.add {f v ρ g u σ : ℝ → Shape n → V} (a : w.Runs f v ρ) (b : w.Runs g u σ) (z : ℂ) :
    w.Runs (fun s x => f s x + z • g s x) (fun s x => v s x + z • u s x) (fun s x => ρ s x + z • σ s x) where
  smooth s hs := (a.smooth s hs).add ((b.smooth s hs).const_smul z)
  cf := a.cf.add (b.cf.const_smul z)
  ck := (a.ck.add (b.ck.const_smul z)).congr fun p hp => kin_add (a.smooth _ hp.1) (b.smooth _ hp.1) z _
  cv := a.cv.add (b.cv.const_smul z)
  cr := a.cr.add (b.cr.const_smul z)
  near A B h := by
    obtain ⟨C, hC, hc⟩ := a.near A B h
    obtain ⟨D, hD, hd⟩ := b.near A B h
    refine ⟨C ∪ D, hC.union hD, fun s hs x hx => ?_⟩
    obtain ⟨a1, a2, a3, a4⟩ := hc s hs x fun m => hx (Or.inl m)
    obtain ⟨b1, b2, b3, b4⟩ := hd s hs x fun m => hx (Or.inr m)
    have s0 : 0 < s := h.trans_le hs.1
    exact ⟨by rw [a1, b1, smul_zero, add_zero], by rw [kin_add (a.smooth s s0) (b.smooth s s0), a2, b2, smul_zero, add_zero], by rw [a3, b3, smul_zero, add_zero], by rw [a4, b4, smul_zero, add_zero]⟩
  df s hs x := ((a.df s hs x).add ((b.df s hs x).const_smul z)).congr_deriv (by module)
  dv s hs x := ((a.dv s hs x).add ((b.dv s hs x).const_smul z)).congr_deriv (by
    simp only [World.push]
    rw [kin_add (a.smooth s hs) (b.smooth s hs), map_add, map_smul]
    module)

/-- Around a size s₀ > 0. -/
theorem around {s₀ : ℝ} (h : 0 < s₀) : ∀ s ∈ Set.Icc (s₀ - s₀ / 2) (s₀ + s₀ / 2), 0 < s := fun s hs => by have := hs.1; linarith

omit [InnerProductSpace ℂ V] in
theorem part_of {s₀ : ℝ} (h : 0 < s₀) {g : ℝ × Shape n → V} (c : ContinuousOn g (Set.Ioi 0 ×ˢ Set.univ)) : ContinuousOn g (Set.Icc (s₀ - s₀ / 2) (s₀ + s₀ / 2) ×ˢ Set.univ) :=
  c.mono (Set.prod_mono (fun s hs => around h s hs) le_rfl)

namespace World.Runs
variable {f v ρ : ℝ → Shape n → V}

theorem push_cont (a : w.Runs f v ρ) : ContinuousOn (fun p : ℝ × Shape n => w.push f p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  have c1 : ContinuousOn (fun p : ℝ × Shape n => ((w.b₁ p.1 : ℝ) : ℂ)) (Set.Ioi 0 ×ˢ Set.univ) := pull (continuousOn_const.mul pw)
  have c2 : ContinuousOn (fun p : ℝ × Shape n => ((w.b₂ p.1 : ℝ) : ℂ)) (Set.Ioi 0 ×ˢ Set.univ) := pull (continuousOn_const.mul pw)
  have c3 : ContinuousOn (fun p : ℝ × Shape n => ((w.b₃ p.1 : ℝ) : ℂ)) (Set.Ioi 0 ×ˢ Set.univ) := pull (continuousOn_const.mul pw)
  have cU : ContinuousOn (fun p : ℝ × Shape n => ((w.U p.2 : ℝ) : ℂ)) (Set.Ioi 0 ×ˢ Set.univ) := (continuous_ofReal.comp (w.smooth.continuous.comp continuous_snd)).continuousOn
  have cH : ContinuousOn (fun p : ℝ × Shape n => w.H (f p.1 p.2)) (Set.Ioi 0 ×ˢ Set.univ) := w.H.continuous.comp_continuousOn a.cf
  refine (((c1.smul a.ck).add ((c2.mul cU).smul a.cf)).add (c3.smul cH)).congr fun p _ => ?_
  simp only [push]; push_cast; rfl

theorem good (a : w.Runs f v ρ) {s : ℝ} (h : 0 < s) :
    HasCompactSupport (f s) ∧ (∀ x, pack (f s) x = f s x) ∧ (∀ x, pack (v s) x = v s x) ∧ (∀ x, pack (ρ s) x = ρ s x) ∧ (∀ x, pack (kin (f s)) x = kin (f s) x) ∧ ∀ x, pack (w.push f s) x = w.push f s x := by
  obtain ⟨C, hC, z⟩ := a.near s s h
  have m : s ∈ Set.Icc s s := ⟨le_rfl, le_rfl⟩
  have one : ∀ {g : ℝ × Shape n → V}, ContinuousOn g (Set.Ioi 0 ×ˢ Set.univ) → Continuous fun x => g (s, x) := fun {g} c => by
    rw [← continuousOn_univ]
    exact c.comp (f := fun x : Shape n => (s, x)) (by fun_prop) fun x _ => ⟨h, trivial⟩
  have cs := bounded hC fun x hx => (z s m x hx).1
  refine ⟨cs, fun x => pack_at (one a.cf) cs x, fun x => pack_at (one a.cv) (bounded hC fun x hx => (z s m x hx).2.2.1) x,
    fun x => pack_at (one a.cr) (bounded hC fun x hx => (z s m x hx).2.2.2) x, fun x => pack_at (one a.ck) (bounded hC fun x hx => (z s m x hx).2.1) x,
    fun x => pack_at (one a.push_cont) (bounded hC fun x hx => ?_) x⟩
  simp only [push]
  rw [(z s m x hx).1, (z s m x hx).2.1, map_zero, smul_zero, smul_zero, smul_zero, add_zero, add_zero]

/-- The two equations of first order, for the states. -/
theorem moves₁ (a : w.Runs f v ρ) {s : ℝ} (h : 0 < s) : HasDerivAt (fun s => pack (f s)) (((w.pace s : ℝ) : ℂ) • pack (v s)) s := by
  obtain ⟨C, hC, z⟩ := a.near (s - s / 2) (s + s / 2) (by linarith)
  have cp : ContinuousOn (fun p : ℝ × Shape n => ((w.pace p.1 : ℝ) : ℂ)) (Set.Ioi 0 ×ˢ Set.univ) := pull (continuousOn_const.mul pw)
  have m := moves (g := fun s x => ((w.pace s : ℝ) : ℂ) • v s x) (by linarith : 0 < s / 2) hC (part_of h a.cf) (part_of h (cp.smul a.cv))
    (fun t ht x hx => (z t ht x hx).1) (fun t ht x hx => by simp only [(z t ht x hx).2.2.1, smul_zero]) fun t ht x => a.df t (around h t ht) x
  refine m.congr_deriv ?_
  ext x
  rw [smul_at, (a.good h).2.2.1 x]
  refine pack_at ?_ ?_ x
  · have : Continuous (v s) := by
      rw [← continuousOn_univ]
      exact a.cv.comp (f := fun x : Shape n => (s, x)) (by fun_prop) fun x _ => ⟨h, trivial⟩
    exact this.const_smul _
  · exact bounded hC fun x hx => by simp only [(z s ⟨by linarith, by linarith⟩ x hx).2.2.1, smul_zero]

theorem moves₂ (a : w.Runs f v ρ) {s : ℝ} (h : 0 < s) : HasDerivAt (fun s => pack (v s)) (-(((w.pace s : ℝ) : ℂ) • (pack (f s) + pack (w.push f s) + pack (ρ s)))) s := by
  obtain ⟨C, hC, z⟩ := a.near (s - s / 2) (s + s / 2) (by linarith)
  have cp : ContinuousOn (fun p : ℝ × Shape n => ((w.pace p.1 : ℝ) : ℂ)) (Set.Ioi 0 ×ˢ Set.univ) := pull (continuousOn_const.mul pw)
  have cg := (cp.smul ((a.cf.add a.push_cont).add a.cr)).neg
  have zg : ∀ t ∈ Set.Icc (s - s / 2) (s + s / 2), ∀ x, x ∉ C → -(((w.pace t : ℝ) : ℂ) • (f t x + w.push f t x + ρ t x)) = 0 := fun t ht x hx => by
    have := z t ht x hx
    simp only [push, this.1, this.2.1, this.2.2.2, map_zero, smul_zero, add_zero, neg_zero]
  have m := moves (g := fun s x => -(((w.pace s : ℝ) : ℂ) • (f s x + w.push f s x + ρ s x))) (by linarith : 0 < s / 2) hC (part_of h a.cv) (part_of h cg)
    (fun t ht x hx => (z t ht x hx).2.2.1) zg fun t ht x => a.dv t (around h t ht) x
  refine m.congr_deriv ?_
  ext x
  have g := a.good h
  rw [neg_at, smul_at, add_at, add_at, g.2.1, g.2.2.2.2.2, g.2.2.2.1]
  refine pack_at ?_ (bounded hC (zg s ⟨by linarith, by linarith⟩)) x
  rw [← continuousOn_univ]
  exact cg.comp (f := fun x : Shape n => (s, x)) (by fun_prop) fun x _ => ⟨h, trivial⟩

end World.Runs

/-- **How an energy changes**, when what it makes of the state is only continuous. -/
theorem energy {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {x a : ℝ → F} {x' : F} {s : ℝ} (dx : HasDerivAt x x' s) (ca : ContinuousAt a s)
    (sym : ∀ᶠ t in 𝓝 s, inner ℂ (x s) (a t) = inner ℂ (a s) (x t)) : HasDerivAt (fun t => (inner ℂ (x t) (a t)).re) (2 * (inner ℂ x' (a s)).re) s := by
  have d1 : HasDerivAt (fun t => inner ℂ (x t - x s) (a t)) (inner ℂ x' (a s)) s := by
    rw [hasDerivAt_iff_tendsto_slope]
    have t1 := (hasDerivAt_iff_tendsto_slope.mp dx).inner (𝕜 := ℂ) (ca.tendsto.mono_left nhdsWithin_le_nhds)
    refine t1.congr fun t => ?_
    rw [slope_def_module, slope_def_module, sub_self, inner_zero_left, sub_zero, ← Complex.coe_smul, inner_smul_left, conj_ofReal, ← Complex.coe_smul, smul_eq_mul]
  have d2 : HasDerivAt (fun t => inner ℂ (a s) (x t)) (inner ℂ (a s) x') s := by simpa using (hasDerivAt_const s (a s)).inner ℂ dx
  have d3 := reCLM.hasFDerivAt.comp_hasDerivAt s (d1.add d2)
  refine (d3.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [sym] with t ht
    simp only [Function.comp, reCLM_apply, Pi.add_apply]
    rw [inner_sub_left, ht]; ring_nf
  · rw [reCLM_apply, add_re, ← inner_conj_symm (a s) x', conj_re]; ring

#print axioms World.Runs.add
#print axioms World.Runs.moves₁
#print axioms World.Runs.moves₂
#print axioms energy
end Runs
