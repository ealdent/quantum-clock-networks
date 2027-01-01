import Schwarzschild
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module

/-!
# The null momentum equations on a space of radial embeddings

Kuchař (169)-(172) motivate the momentum representation. Here the coordinates
are the regular Kruskal U,V. The state is a complex functional of entire real
functions. We impose no endpoint falloffs and use all directional variations
within the stated domain. This is a differentiation problem before completion
in a Hilbert norm.
-/

noncomputable section

namespace Schwarzschild

abbrev Embedding := (ℝ → ℝ) × (ℝ → ℝ)

namespace Embedding

def Oriented (X : Embedding) : Prop :=
  ∀ r, ∃ u v, HasDerivAt X.1 u r ∧ HasDerivAt X.2 v r ∧ u < 0 ∧ 0 < v

/-- Oriented spacelike immersions avoiding the curvature singularity.
    The horizons and the bifurcation sphere are included. -/
def Allowed (X : Embedding) : Prop := Oriented X ∧ ∀ r, X.1 r * X.2 r < 1

/-- The actual reconstructed vacuum slices belong to this domain. -/
def ofSlice (s : Slice) (c : ℝ) : Embedding :=
  (fun r => (s.chart c r).U, fun r => (s.chart c r).V)

theorem vacuum_allowed (s : Slice) (c : ℝ) (reg : ∀ r, s.RegularAt r)
    (hm : ∀ r, 0 < s.mass r) (hc : Continuous (fun r => (s.jet r).rateA))
    (vac : ∀ r, (s.jet r).H = 0 ∧ (s.jet r).D = 0) :
    Allowed (ofSlice s c) := by
  constructor
  · intro r
    obtain ⟨hu, hv⟩ := s.kruskal_derivatives c r (reg r) (hm r) hc
    obtain ⟨_, _, u, v⟩ := (s.vacuum_kruskal c r (reg r) (hm r) hc).mp (vac r)
    rw [hu.deriv] at u
    rw [hv.deriv] at v
    exact ⟨_, _, hu, hv, u, v⟩
  · exact fun r => (s.jet r).inside_domain (s.scales c r (reg r) (hm r))

/-- The standard zero Kruskal-time embedding. -/
def base : Embedding := (fun r => -r, fun r => r)

/-- Set Kruskal time to zero at fixed spatial coordinate (V-U)/2. -/
def flatten (X : Embedding) : Embedding :=
  (fun r => (X.1 r - X.2 r) / 2, fun r => (X.2 r - X.1 r) / 2)

def mix (X Y : Embedding) (t : ℝ) : Embedding := (1 - t) • X + t • Y

theorem base_allowed : Allowed base := by
  constructor
  · intro r
    exact ⟨_, _, (hasDerivAt_id' r).fun_neg, hasDerivAt_id' r, by norm_num, by norm_num⟩
  · intro r
    change -r * r < 1
    nlinarith [sq_nonneg r]

theorem orient_mix {X Y : Embedding} (hx : Oriented X) (hy : Oriented Y)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : Oriented (mix X Y t) := by
  intro r
  obtain ⟨u, v, hu, hv, nu, pv⟩ := hx r
  obtain ⟨a, b, ha, hb, na, pb⟩ := hy r
  refine ⟨_, _, (hu.const_mul (1-t)).fun_add (ha.const_mul t),
    (hv.const_mul (1-t)).fun_add (hb.const_mul t), ?_, ?_⟩
  · rcases ht.1.eq_or_lt with h | h
    · simpa [← h] using nu
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) nu.le)
      (mul_neg_of_pos_of_neg h na)
  · rcases ht.1.eq_or_lt with h | h
    · simpa [← h] using pv
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) pv.le) (mul_pos h pb)

/-- In the first segment U V decreases, so the singularity cannot be reached. -/
theorem to_flat {X : Embedding} (h : Allowed X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Allowed (mix X (flatten X) t) := by
  constructor
  · apply orient_mix h.1 _ ht
    intro r
    obtain ⟨u, v, hu, hv, nu, pv⟩ := h.1 r
    exact ⟨_, _, (hu.fun_sub hv).div_const 2, (hv.fun_sub hu).div_const 2,
      by linarith, by linarith⟩
  · intro r
    have e : (mix X (flatten X) t).1 r * (mix X (flatten X) t).2 r =
        X.1 r * X.2 r - t * (2 - t) * (X.1 r + X.2 r) ^ 2 / 4 := by
      simp only [mix, flatten, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    apply lt_of_le_of_lt (sub_le_self _ _) (h.2 r)
    exact div_nonneg (mul_nonneg (mul_nonneg ht.1 (by linarith [ht.2])) (sq_nonneg _)) (by norm_num)

/-- The second segment joins two zero-time slices. -/
theorem to_base {X : Embedding} (h : Allowed X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Allowed (mix (flatten X) base t) := by
  have hflat := to_flat h (Set.right_mem_Icc.mpr zero_le_one)
  simp only [mix, sub_self, zero_smul, one_smul, zero_add] at hflat
  refine ⟨orient_mix hflat.1 base_allowed.1 ht, ?_⟩
  intro r
  have e : (mix (flatten X) base t).1 r = -(mix (flatten X) base t).2 r := by
    simp only [mix, flatten, base, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  nlinarith [sq_nonneg ((mix (flatten X) base t).2 r)]

end Embedding

namespace Quantum

open Embedding

abbrev State := ℝ → Embedding → ℂ
abbrev Differential := Embedding →ₗ[ℝ] ℂ

/-- Directions are whole pairs of functions. Only parameter values for which
    the varied embedding is allowed enter the derivative. -/
def times (X W : Embedding) : Set ℝ := {t | Allowed (X + t • W)}

def HasVariation (ψ : State) (m : ℝ) (X : Embedding) (A : Differential) : Prop :=
  ∀ W : Embedding, HasDerivWithinAt (fun t : ℝ => ψ m (X + t • W)) (A W) (times X W) 0

/-- Smearing the two momenta with real functions. -/
def momentum (A : Differential) (W : Embedding) := -Complex.I * A W

/-- A first variation exists on the chart and each family of smeared null
    momentum equations holds. The remaining label is positive mass. -/
def Dirac (ψ : State) : Prop :=
  ∀ m : ℝ, 0 < m → ∀ X, Allowed X → ∃ A : Differential,
    HasVariation ψ m X A ∧ (∀ u, momentum A (u, 0) = 0) ∧ (∀ v, momentum A (0, v) = 0)

theorem kills_all {A : Differential}
    (hu : ∀ u, momentum A (u, 0) = 0) (hv : ∀ v, momentum A (0, v) = 0)
    (W : Embedding) : A W = 0 := by
  have hn := neg_ne_zero.mpr Complex.I_ne_zero
  have a := (mul_eq_zero.mp (hu W.1)).resolve_left hn
  have b := (mul_eq_zero.mp (hv W.2)).resolve_left hn
  have e : W = (W.1, 0) + (0, W.2) := by simp
  rw [e, map_add, a, b, add_zero]

/-- Translate the directional derivative at each point of a segment into a
    derivative on the unit interval, including its two endpoints. -/
theorem segment_derivative {ψ : State} (h : Dirac ψ) {m : ℝ} (hm : 0 < m)
    {X Y : Embedding} (line : ∀ t ∈ Set.Icc (0 : ℝ) 1, Allowed (mix X Y t))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s => ψ m (mix X Y s)) 0 (Set.Icc (0 : ℝ) 1) t := by
  obtain ⟨A, d, hu, hv⟩ := h m hm _ (line t ht)
  have hd := d (Y - X)
  rw [kills_all hu hv] at hd
  have e (s : ℝ) : mix X Y t + (s - t) • (Y - X) = mix X Y s := by
    unfold mix
    module
  have maps : Set.MapsTo (fun s => s - t) (Set.Icc (0 : ℝ) 1) (times (mix X Y t) (Y - X)) := by
    intro s hs
    change Allowed (mix X Y t + (s - t) • (Y - X))
    rw [e]
    exact line s hs
  have ds := ((hasDerivAt_id' t).sub_const t).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
  have hcomp := hd.scomp_of_eq t ds maps (sub_self t).symm
  simp only [Function.comp_def, e, smul_zero] at hcomp
  exact hcomp

/-- The mean value estimate is applied only to a real parameter. -/
theorem segment_constant {ψ : State} (h : Dirac ψ) {m : ℝ} (hm : 0 < m)
    {X Y : Embedding} (line : ∀ t ∈ Set.Icc (0 : ℝ) 1, Allowed (mix X Y t)) :
    ψ m X = ψ m Y := by
  have bound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => ψ m (mix X Y s)) (f' := fun _ => (0 : ℂ)) (C := 0)
    (segment_derivative h hm line) (fun _ _ => by simp) (convex_Icc (0 : ℝ) 1)
    (Set.right_mem_Icc.mpr zero_le_one) (Set.left_mem_Icc.mpr zero_le_one)
  simpa [mix, sub_eq_zero] using bound

/-- K (171)-(172) in the two regular null coordinates on our domain. The
    equivalence includes the converse for arbitrary mass dependence. -/
theorem dirac_iff_mass (ψ : State) :
    Dirac ψ ↔ ∃ f : ℝ → ℂ, ∀ m, 0 < m → ∀ X, Allowed X → ψ m X = f m := by
  constructor
  · intro h
    refine ⟨fun m => ψ m base, ?_⟩
    intro m hm X hx
    exact (segment_constant h hm (X := X) (Y := flatten X) (fun _ ht => to_flat hx ht)).trans
      (segment_constant h hm (X := flatten X) (Y := base) (fun _ ht => to_base hx ht))
  · rintro ⟨f, hf⟩ m hm X hx
    refine ⟨0, ?_, ?_, ?_⟩
    · intro W
      refine (hasDerivWithinAt_const (0 : ℝ) (times X W) (f m)).congr ?_ ?_
      · exact fun t ht => hf m hm _ ht
      · simpa using hf m hm X hx
    · simp [momentum]
    · simp [momentum]

/-- Pull the functional back to any two vacuum ADM slices of equal positive
    mass. Both choices of boost at the reference sphere are arbitrary. -/
theorem on_vacuum {ψ : State} (h : Dirac ψ) (s p : Slice) (c d r t : ℝ)
    (hs : ∀ x, s.RegularAt x) (hp : ∀ x, p.RegularAt x)
    (cs : Continuous (fun x => (s.jet x).rateA)) (cp : Continuous (fun x => (p.jet x).rateA))
    (vs : ∀ x, (s.jet x).H = 0 ∧ (s.jet x).D = 0)
    (vp : ∀ x, (p.jet x).H = 0 ∧ (p.jet x).D = 0)
    (hm : 0 < s.mass r) (he : s.mass r = p.mass t) :
    ψ (s.mass r) (ofSlice s c) = ψ (p.mass t) (ofSlice p d) := by
  have sm (x : ℝ) : 0 < s.mass x := (s.mass_constant hs vs r x) ▸ hm
  have pm (x : ℝ) : 0 < p.mass x := (he.trans (p.mass_constant hp vp t x)) ▸ hm
  obtain ⟨f, hf⟩ := (dirac_iff_mass ψ).mp h
  rw [hf _ hm _ (vacuum_allowed s c hs sm cs vs),
    hf _ (pm t) _ (vacuum_allowed p d hp pm cp vp), he]

end Quantum

#print axioms Embedding.vacuum_allowed
#print axioms Embedding.to_flat
#print axioms Embedding.to_base
#print axioms Quantum.kills_all
#print axioms Quantum.segment_constant
#print axioms Quantum.dirac_iff_mass
#print axioms Quantum.on_vacuum

end Schwarzschild
