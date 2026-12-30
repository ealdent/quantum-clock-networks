import ModularTime.GowWeyl

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Input
variable {w : Probe E} (x : Input w)
open Complex (I)

theorem undo (u : ℝ) : HasDerivAt (fun v => w.U (-v) x.ψ) (-(w.U (-u) x.A)) u := by
  simpa only [Function.comp_def,neg_smul,one_smul] using
    (x.move (-u)).scomp (h:=fun v => -v) u (hasDerivAt_id' u).neg

theorem left_change (u : ℝ) : ⟪x.A,w.U u x.ψ⟫_ℂ= -x.change u := by
  have i := (x.undo u).inner ℂ (hasDerivAt_const u x.ψ)
  have d : HasDerivAt x.χ (-⟪x.A,w.U u x.ψ⟫_ℂ) u := by
    unfold χ
    simpa only [w.back,inner_zero_right,inner_neg_left,zero_add] using i
  exact neg_eq_iff_eq_neg.mp (d.unique (x.dχ u))

theorem commutator (u : ℝ) :
    ⟪x.B,w.U u x.ψ⟫_ℂ+⟪w.U (-u) x.ψ,x.B⟫_ℂ= -(u:ℂ)*I*x.χ u := by
  have i := (Probe.mapped (w.U (-u)) x.dB).inner ℂ x.dB
  have d := ((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul (-(u:ℂ))).mul_const I
  have k := d.cexp.mul_const (x.χ u)
  have r : HasDerivAt (fun v : ℝ => Complex.exp (-(u:ℂ)*v*I)*x.χ u)
      (⟪w.U (-u) x.ψ,x.B⟫_ℂ+⟪x.B,w.U u x.ψ⟫_ℂ) 0 := by
    rw [w.back u x.B x.ψ]
    simpa only [w.V0,w.twist,χ] using i
  rw [add_comm]
  exact r.unique (by simpa using k)

theorem infinitesimal :
    -⟪x.A,x.B⟫_ℂ+⟪x.B,x.A⟫_ℂ= -I := by
  have a := (hasDerivAt_const (0:ℝ) x.B).inner ℂ x.dA
  have b := (x.undo 0).inner ℂ (hasDerivAt_const (0:ℝ) x.B)
  have c := (hasDerivAt_id' (0:ℝ)).ofReal_comp.neg
  have d := (c.mul_const I).fun_mul (x.dχ 0)
  have e : HasDerivAt (fun u : ℝ => -(u:ℂ)*I*x.χ u)
      (-⟪x.A,x.B⟫_ℂ+⟪x.B,x.A⟫_ℂ) 0 := by
    rw [add_comm]
    simpa only [x.commutator,inner_zero_left,inner_zero_right,neg_zero,w.U0,
      inner_neg_left,add_zero,zero_add] using a.fun_add b
  exact e.unique (by simpa [x.χ_zero] using d)

theorem imag : (⟪x.A,x.B⟫_ℂ).im=1/2 := by
  have p := congrArg Complex.im x.infinitesimal
  have r : ⟪x.B,x.A⟫_ℂ=(starRingEnd ℂ) ⟪x.A,x.B⟫_ℂ := inner_conj_symm _ _ |>.symm
  rw [r] at p
  simp only [Complex.add_im,Complex.neg_im,Complex.conj_im,Complex.I_im] at p
  linarith
end Input
end ModularTime.Gowdy

