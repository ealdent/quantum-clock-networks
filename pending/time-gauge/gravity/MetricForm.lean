import ShiftSymmetry

/-!
# Symmetry tests allowing a degenerate form

J is a linear realization into a complex inner product space. All statements
allow nontrivial kernel and require no completeness or operator extensions.
-/

noncomputable section
namespace Wheeler.Positivity
open FieldTest
open scoped InnerProductSpace ComplexConjugate

variable {W K : Type} [AddCommGroup W] [Module ℂ W]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {J : W →ₗ[ℂ] K} {H M : Module.End ℂ W}

def comm (H M : Module.End ℂ W) : Module.End ℂ W := H.comp M - M.comp H

theorem comm_apply (w : W) : comm H M w = H (M w) - M (H w) := rfl

theorem comm_skew (hH : formSymmetric J H) (hM : formSymmetric J M) (v w : W) :
    ⟪J (comm H M v), J w⟫_ℂ + ⟪J v, J (comm H M w)⟫_ℂ = 0 := by
  rw [comm_apply, comm_apply, map_sub, map_sub, inner_sub_left, inner_sub_right,
    hH, hM, hM, hH]
  abel

/-- The two commutator values force Mv to be null for every real c,
    even when the ordering correction is present. -/
theorem comm_null (hH : formSymmetric J H) (hM : formSymmetric J M)
    (v : W) {a c : ℝ} (ha : a ≠ 0)
    (h₁ : comm H M v = (c : ℂ) • M v)
    (h₂ : comm H M (M v) = (a : ℂ) • M v + (c : ℂ) • M (M v)) :
    J (M v) = 0 := by
  by_cases hc : c = 0
  · subst c
    have e := comm_skew hH hM (M v) (M v)
    rw [h₂, Complex.ofReal_zero, zero_smul, add_zero, map_smul, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal] at e
    exact inner_self_eq_zero.mp
      ((mul_eq_zero.mp (twice_zero e)).resolve_left (Complex.ofReal_ne_zero.mpr ha))
  · have ne := Complex.ofReal_ne_zero.mpr hc
    have m := comm_skew hH hM v v
    rw [h₁, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hM] at m
    have z := (mul_eq_zero.mp (twice_zero m)).resolve_left ne
    have e := comm_skew hH hM v (M v)
    rw [h₁, h₂, map_add, map_smul, map_smul, map_smul, inner_smul_left,
      Complex.conj_ofReal, inner_add_right, inner_smul_right, inner_smul_right, z, mul_zero,
      zero_add, ← hM v (M v)] at e
    exact inner_self_eq_zero.mp ((mul_eq_zero.mp (twice_zero e)).resolve_left ne)

open TorusSpace

/-- A smeared spatial density of weight one transforms by transport
    of its scalar smearing. Only coordinate shifts are needed. -/
structure Transport (V : R → W) (D : Fin 3 → R → Module.End ℂ W) : Prop where
  add : ∀ f g, V (f + g) = V f + V g
  act : ∀ i h f, D i h (V f) = Complex.I • V (h * chart.d i f)

namespace Transport
variable {V : R → W} {D : Fin 3 → R → Module.End ℂ W}

private theorem split (i : Fin 3) (f : R) :
    f * cs i * chart.d i (sn i) + (-(f * sn i)) * chart.d i (cs i) = f := by
  rw [d_sn, d_cs, if_pos rfl, if_pos rfl]
  have eq {S : Type} [CommRing S] (a b x : S) (h : a ^ 2 + b ^ 2 = 1) :
      x * b * b + (-(x * a)) * (-a) = x := by linear_combination x * h
  exact eq _ _ _ (circle i)

/-- A smearing constant along one coordinate is orthogonal to all
    transported smearings in that direction, hence to itself. -/
theorem invariant_null (h : Transport V D) (i : Fin 3)
    (hs : ∀ u, formSymmetric J (D i u)) {f : R} (hf : chart.d i f = 0) :
    J (V f) = 0 := by
  have vz : V 0 = 0 := by
    have e := h.add 0 0
    rw [zero_add] at e
    exact add_eq_left.mp e.symm
  have ortho (u g : R) : ⟪J (V f), J (V (u * chart.d i g))⟫_ℂ = 0 := by
    have e := hs u (V f) (V g)
    rw [h.act, hf, mul_zero, vz, smul_zero, map_zero, inner_zero_left, h.act, map_smul,
      inner_smul_right] at e
    exact (mul_eq_zero.mp e.symm).resolve_left Complex.I_ne_zero
  have gen (g : R) : ⟪J (V f), J (V g)⟫_ℂ = 0 := by
    have e := congrArg V (split i g)
    rw [h.add] at e
    rw [← e, map_add, inner_add_right, ortho, ortho, zero_add]
  exact inner_self_eq_zero.mp (gen f)

/-- Two independent families of coordinate shifts force *every* smearing
    to be null. First kill sin and cos in a transverse coordinate. Then
    stability of the kernel under the other shifts gives arbitrary f. -/
theorem all_null (h : Transport V D) (hs : ∀ i u, formSymmetric J (D i u)) (f : R) :
    J (V f) = 0 := by
  have a := h.invariant_null 0 (hs 0) (f := sn 1) (by simp [d_sn])
  have b := h.invariant_null 0 (hs 0) (f := cs 1) (by simp [d_cs])
  have kill (u g : R) (n : J (V g) = 0) : J (V (u * chart.d 1 g)) = 0 := by
    have e := null_stable (hs 1 u) n
    rw [h.act, map_smul] at e
    exact (smul_eq_zero.mp e).resolve_left Complex.I_ne_zero
  have e := congrArg V (split 1 f)
  rw [h.add] at e
  rw [← e, map_add, kill _ _ a, kill _ _ b, zero_add]

end Transport

#print axioms comm_skew
#print axioms comm_null
#print axioms Transport.invariant_null
#print axioms Transport.all_null
end Wheeler.Positivity
