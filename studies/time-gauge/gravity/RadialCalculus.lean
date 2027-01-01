import RadialPolymer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Derivative certificates for the periodic model

The expressions used in the jet calculation are checked along ordinary
real curves. A curve can vary the fields or follow them along s. The
smeared identity keeps both boundary contributions.
-/
noncomputable section
namespace Radial.Polymer
open Real Gradient MeasureTheory

/-- Tangent of the eight arguments of h. The normalized variables vary
independently here. For a physical variation their changes include δb. -/
structure Tangent where
  r : ℝ
  k : ℝ
  f : ℝ
  P : ℝ
  T : ℝ
  u : ℝ
  v : ℝ
  w : ℝ

/-- Differentiating the trigonometric coefficients and the potential along
a curve. The normalization parameter ell is held constant. -/
structure Changes (a : ℝ → Param) (x : ℝ) (dr dk df : ℝ) : Prop where
  r : HasDerivAt (fun s => (a s).r) dr x
  t : HasDerivAt (fun s => (a s).t) 0 x
  F : HasDerivAt (fun s => (a s).F) (2 * (a x).g * dk) x
  c : HasDerivAt (fun s => (a s).c) (-2 * (a x).t * (a x).g * dk) x
  g : HasDerivAt (fun s => (a s).g) ((2 * (a x).c - 1) * dk) x
  V : HasDerivAt (fun s => (a s).V) ((a x).Vf * df) x

theorem periodic_changes {ell : ℝ} (ne : ell ≠ 0)
    {r k f V : ℝ → ℝ} {x dr dk df : ℝ} (v1 : ℝ → ℝ)
    (hr : HasDerivAt r dr x) (hk : HasDerivAt k dk x)
    (hf : HasDerivAt f df x) (hV : DifferentiableAt ℝ V (f x)) :
    Changes (fun s => periodic (r s) ell (k s) (V (f s)) (deriv V (f s)) (v1 s))
      x dr dk df := by
  have hs := (hk.const_mul ell).sin
  have hc := (hk.const_mul ell).cos
  refine ⟨hr, hasDerivAt_const _ _, ?_, ?_, ?_, hV.hasDerivAt.comp x hf⟩
  · convert (hs.div_const ell).fun_pow 2 using 1
    simp only [periodic, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
  · convert hc.fun_pow 2 using 1
    simp only [periodic, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
  · convert (hs.fun_mul hc).div_const ell using 1
    simp only [periodic]
    field_simp
    linear_combination dk * sin_sq_add_cos_sq (ell * k x)

structure Curve (a : ℝ → Param) (j : ℝ → Jet) (x : ℝ) (z : Tangent) : Prop where
  par : Changes a x z.r z.k z.f
  P : HasDerivAt (fun s => (j s).P) z.P x
  T : HasDerivAt (fun s => (j s).T) z.T x
  u : HasDerivAt (fun s => (j s).u) z.u x
  v : HasDerivAt (fun s => (j s).v) z.v x
  w : HasDerivAt (fun s => (j s).w) z.w x

variable {a : ℝ → Param} {j : ℝ → Jet} {x : ℝ} {z : Tangent} (σ : ℝ)

def chain (d : Data) (z : Tangent) : ℝ :=
  d.hr * z.r + d.hk * z.k + d.hf * z.f + d.hP * z.P +
  d.hT * z.T + d.hu * z.u + d.hv * z.v + d.hw * z.w

private theorem dQ (hr : (a x).r ≠ 0) (h : Curve a j x z) :
    HasDerivAt (fun s => Q (a s) (j s))
      ((-(j x).u ^ 2 / 2 - (j x).T ^ 2 / (2 * (a x).r ^ 2) +
      3 * (a x).r ^ 2 * (j x).w ^ 2 / 2) * z.r + (j x).T / (a x).r * z.T -
      (a x).r * (j x).u * z.u + (a x).r ^ 3 * (j x).w * z.w) x := by
  have h₁ := (h.par.r.neg.fun_mul (h.u.fun_pow 2)).div_const 2
  have h₂ := (h.T.fun_pow 2).div (h.par.r.const_mul 2) (by simp [hr])
  have h₃ := ((h.par.r.fun_pow 3).fun_mul (h.w.fun_pow 2)).div_const 2
  convert (h₁.add h₂).add h₃ using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.neg_apply]
  field_simp
  ring

private theorem dFactor (h : Curve a j x z) :
    HasDerivAt (fun s => factor (a s) (j s))
      (2 * (a x).t * ((a x).r * z.r * (j x).u ^ 2 + (a x).r ^ 2 * (j x).u * z.u)) x := by
  convert ((h.par.t.fun_mul (h.par.r.fun_pow 2)).fun_mul (h.u.fun_pow 2)).const_add 1 using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- All partial derivatives of h are certified simultaneously. -/
theorem dh (hr : (a x).r ≠ 0) (hc : Curve a j x z) :
    HasDerivAt (fun s => h (a s) σ (j s)) (chain (data (a x) σ (j x)) z) x := by
  have h₁ := (hc.par.F.const_add 1).neg.div (hc.par.r.const_mul 2) (by simp [hr])
  have h₂ := hc.par.r.fun_mul hc.par.V
  have h₃ := (hc.P.fun_mul hc.par.g).fun_mul (dFactor hc)
  have h₄ := hc.par.c.fun_mul (dQ hr hc)
  have h₅ := (((hc.par.t.fun_mul hc.par.g).fun_mul
    (hc.par.r.fun_pow 2)).fun_mul hc.u).fun_mul
    ((hc.v.const_mul 2).add ((hc.T.const_mul σ).fun_mul hc.w))
  convert (((h₁.add h₂).add h₃).add h₄).add h₅ using 1
  simp only [chain, data, Q, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.neg_apply, Pi.add_apply]
  field_simp
  ring

def spatial (a : Param) (j : Jet) : Tangent :=
  ⟨j.u,j.v,j.w,j.P1,j.T1,j.u1,a.v1,j.w1⟩

theorem spatial_derivatives (hc : Curve a j x (spatial (a x) (j x))) :
    let d := fun s => data (a s) σ (j s)
    HasDerivAt (fun s => (d s).hu) (d x).huDot x ∧
    HasDerivAt (fun s => (d s).hv) (d x).hvDot x ∧
    HasDerivAt (fun s => (d s).hw) (d x).hwDot x ∧
    HasDerivAt (fun s => (d s).hP) (d x).hPDot x ∧
    HasDerivAt (fun s => (d s).l) (lDot (d x) (j x)) x := by
  have h₀ := ((hc.par.t.fun_mul hc.par.g).fun_mul (hc.par.r.fun_pow 2))
  have h₁ := ((((hc.P.const_mul 2).fun_mul hc.par.g).fun_mul
    hc.par.t).fun_mul (hc.par.r.fun_pow 2)).fun_mul hc.u
  have h₂ := (hc.par.c.fun_mul hc.par.r).fun_mul hc.u
  have h₃ := h₀.fun_mul ((hc.v.const_mul 2).add ((hc.T.const_mul σ).fun_mul hc.w))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · convert (h₁.sub h₂).add h₃ using 1
    simp only [data, spatial, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.add_apply]
    ring
  · convert ((((hc.par.t.const_mul 2).fun_mul hc.par.g).fun_mul
        (hc.par.r.fun_pow 2)).fun_mul hc.u) using 1
    simp only [data, spatial, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  · have h₄ := (hc.par.c.fun_mul (hc.par.r.fun_pow 3)).fun_mul hc.w
    have h₅ := ((((hc.par.t.const_mul σ).fun_mul hc.par.g).fun_mul
      (hc.par.r.fun_pow 2)).fun_mul hc.u).fun_mul hc.T
    convert h₄.add h₅ using 1
    simp only [data, spatial, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  · convert hc.par.g.fun_mul (dFactor hc) using 1
    simp only [data, spatial]
    ring
  · convert hc.par.c.fun_mul (hc.par.r.fun_pow 2) using 1
    simp only [data, spatial, lDot, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring

/-- Tangent in normalized variables corresponding to δ of the original
fields. Every occurrence of division by b contributes a subtraction. -/
def tangent (p : Jet) (v : Variation) : Tangent :=
  ⟨v.r,v.k,v.f,v.p - v.b * p.P,v.t - v.b * p.T,v.r1 - v.b * p.u,
   v.k1 - v.b * p.v,v.f1 - v.b * p.w⟩

/-- Changes in ds and in Ṅ cancel in the second summand. -/
theorem physical_variation (N : Lapse) (v : Variation) (hr : (a 0).r ≠ 0)
    (hc : Curve a j 0 (tangent (j 0) v)) :
    HasDerivAt (fun e => (1 + e * v.b) * N.n * h (a e) σ (j e) -
      N.d * (data (a e) σ (j e)).l * (j e).u)
      (vary (data (a 0) σ (j 0)) (j 0) N v) 0 := by
  have h₁ := ((((hasDerivAt_id' (0 : ℝ)).mul_const v.b).const_add 1).mul_const N.n).fun_mul
    (dh σ hr hc)
  have h₂ := ((hc.par.c.fun_mul (hc.par.r.fun_pow 2)).const_mul N.d).fun_mul hc.u
  convert h₁.sub h₂ using 1
  simp only [vary, chain, tangent, data, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- Lapse jets are changes in the coordinate s. -/
def LapseAt (N : ℝ → Lapse) (s : ℝ) : Prop :=
  HasDerivAt (fun y => (N y).n) (N s).d s ∧ HasDerivAt (fun y => (N y).d) (N s).dd s

variable {N M : ℝ → Lapse}

theorem current_derivative (hc : Curve a j x (spatial (a x) (j x)))
    (hn : LapseAt N x) (hm : LapseAt M x) :
    HasDerivAt (fun s => current (data (a s) σ (j s)) (N s) (M s))
      (currentDot (data (a x) σ (j x)) (j x) (N x) (M x)) x := by
  have hw : HasDerivAt (fun s => wedge (N s) (M s)) (wedgeDot (N x) (M x)) x := by
    convert (hn.1.fun_mul hm.2).sub (hm.1.fun_mul hn.2) using 1
    unfold wedgeDot
    ring
  obtain ⟨_,_,_,hp,hl⟩ := spatial_derivatives σ hc
  exact (hl.fun_mul hp).fun_mul hw

def normalPB (a : Param) (σ : ℝ) (j : Jet) (N M : Lapse) : ℝ :=
  pb (grad (data a σ j) j N) (grad (data a σ j) j M)

def predicted (a : Param) (j : Jet) (N M : Lapse) : ℝ :=
  wedge N M * (beta a j * a.r ^ 2 * momentum j)

/-- Finite-interval positive-sign bracket for ordinary differentiable
profiles, with the explicit endpoint correction. -/
theorem integrated {l u : ℝ}
    (hc : ∀ s ∈ Set.uIcc l u, Curve a j s (spatial (a s) (j s)))
    (hr : ∀ s ∈ Set.uIcc l u, (a s).r ≠ 0)
    (ht : ∀ s ∈ Set.uIcc l u, (a s).c ^ 2 + (a s).t * (a s).g ^ 2 = (a s).c)
    (hn : ∀ s ∈ Set.uIcc l u, LapseAt N s)
    (hm : ∀ s ∈ Set.uIcc l u, LapseAt M s)
    (hp : IntervalIntegrable (fun s => predicted (a s) (j s) (N s) (M s)) volume l u)
    (hb : IntervalIntegrable (fun s => normalPB (a s) 1 (j s) (N s) (M s)) volume l u) :
    (∫ s in l..u, normalPB (a s) 1 (j s) (N s) (M s)) =
      (∫ s in l..u, predicted (a s) (j s) (N s) (M s)) -
      (current (data (a u) 1 (j u)) (N u) (M u) -
       current (data (a l) 1 (j l)) (N l) (M l)) := by
  have hder (s : ℝ) (hs : s ∈ Set.uIcc l u) :
      HasDerivAt (fun t => current (data (a t) 1 (j t)) (N t) (M t))
        (predicted (a s) (j s) (N s) (M s) - normalPB (a s) 1 (j s) (N s) (M s)) s := by
    have h₁ := bracket (a s) 1 (j s) (N s) (M s)
    rw [positive_coefficient _ _ (hr s hs) (ht s hs), add_comm] at h₁
    unfold predicted normalPB
    rw [← eq_sub_iff_add_eq.mpr h₁]
    exact current_derivative 1 (hc s hs) (hn s hs) (hm s hs)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hp.sub hb),
    intervalIntegral.integral_sub hp hb, sub_sub_cancel]

#print axioms periodic_changes
#print axioms dh
#print axioms spatial_derivatives
#print axioms physical_variation
#print axioms integrated

end Radial.Polymer
