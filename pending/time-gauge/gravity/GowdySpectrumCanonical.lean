import GowdySpectrumChirp

/-!
# The two weak canonical transformation laws

Integration by parts on the actual packet representatives shows that
the unitary realizes the triangular canonical transformation. No
invariance of the original packet domain under squeezing is assumed.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048

namespace Triangular
variable {r : ℝ} (hr : 0 < r) (s : ℝ)


def wave (g : Packet) (x : ℝ) := envelope hr s x * g.ψ (x/r)

def velocity (r s : ℝ) (g : Packet) : Packet :=
  .add (.scale (Complex.I * s * r) g.Q) (.scale (1/(r:ℂ)) g.D)

theorem wave_ae (g : Packet) : ⇑(V hr s g.read) =ᵐ[volume] wave hr s g := by
  filter_upwards [agrees_all hr s g.read,(rescale_ae hr).ae_eq g.read_ae] with x hx hg
  change g.read (x/r) = g.ψ (x/r) at hg
  rw [hx,hg]
  rfl

theorem wave_mem (g : Packet) : MemLp (wave hr s g) 2 volume :=
  (Lp.memLp _).ae_eq (wave_ae hr s g)

theorem wave_inner (f g : Packet) :
    ⟪f.read,V hr s g.read⟫_ℂ = ∫ x, conj (f.ψ x) * wave hr s g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.read_ae,wave_ae hr s g] with x hf hg
  rw [hf,hg]
  exact RCLike.inner_apply' _ _

theorem wave_deriv (g : Packet) (x : ℝ) :
    HasDerivAt (wave hr s g) (wave hr s (velocity r s g) x) x := by
  have h := ((((hasDerivAt_id' x).pow 2).const_mul s).div_const 2).ofReal_comp
  have he := ((h.mul_const Complex.I).cexp).const_mul (scalar hr s)
  have hd := (g.smooth (x/r)).scomp x ((hasDerivAt_id' x).div_const r)
  convert he.mul hd using 1
  simp only [wave,velocity,envelope,phase,Packet.ψ,Complex.real_smul,Pi.pow_apply,Function.comp_apply]
  push_cast
  have h0 : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp

theorem Q_weak (f g : Packet) :
    ⟪f.Q.read,V hr s g.read⟫_ℂ = (r:ℂ) * ⟪f.read,V hr s g.Q.read⟫_ℂ := by
  rw [wave_inner,wave_inner,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [wave,Packet.ψ,map_mul,Complex.conj_ofReal,Complex.ofReal_div]
  have h0 : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp

theorem D_weak (f g : Packet) :
    ⟪f.read,V hr s (velocity r s g).read⟫_ℂ = -⟪f.D.read,V hr s g.read⟫_ℂ := by
  rw [wave_inner,wave_inner]
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x => conj (f.ψ x)) (u' := fun x => conj (f.D.ψ x))
    (v := wave hr s g) (v' := wave hr s (velocity r s g))
    (fun x => Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (f.smooth x))
    (wave_deriv hr s g) (f.mem.star.integrable_mul (wave_mem hr s (velocity r s g)))
    (f.D.mem.star.integrable_mul (wave_mem hr s g))
    (f.mem.star.integrable_mul (wave_mem hr s g))

theorem P_weak (f g : Packet) :
    ⟪f.P.read,V hr s g.read⟫_ℂ =
      (s:ℂ) * r * ⟪f.read,V hr s g.Q.read⟫_ℂ +
      (1/(r:ℂ)) * ⟪f.read,V hr s g.P.read⟫_ℂ := by
  have h := D_weak hr s f g
  simp only [velocity,Packet.P,Packet.read_scale,Packet.read_add,map_add,map_smul,
    inner_add_right,inner_smul_right,inner_smul_left,map_neg,Complex.conj_I,neg_neg] at h ⊢
  have he := congrArg Neg.neg h.symm
  rw [neg_neg] at he
  rw [he]
  ring_nf
  simp only [Complex.I_sq]
  ring

#print axioms wave_deriv
#print axioms Q_weak
#print axioms P_weak
end Triangular
end ADM.Gowdy.Operator.Spectrum
