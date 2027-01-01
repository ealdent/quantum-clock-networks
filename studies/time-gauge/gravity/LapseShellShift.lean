import LapseShellWard

/-! # From the ordinary weak bracket and spatial Leibniz rule to the real skew form

There is no restriction on the position-independent term at the state ψ,
and no need to bound its derivatives. It cancels before integration.
-/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
open TorusSpace Quantum Quantum.LocalHessian
open Quantum.LatticeTT (mean_product d_sine d_cosine phase_quarter)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
namespace Torus
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {u : Study R (State μ F)} {v : Ω → Volume} {m : Ω → Flux}

/-- A spatial output on each F_p ψ. The tail term may contain the action
on the state, a density correction and a zeroth-order fiber action. -/
structure Shift (u : Study R (State μ F)) (v : Ω → Volume) (m : Ω → Flux) (β : ℝ) where
  out : R → R → State μ F
  tail : R → Ω → F
  rule : ∀ N, Study.Pulse modes N → ∀ p, ∀ᵐ z ∂μ,
    out N p z = ((v z).A p:ℂ) • tail N z +
      ((β * (m z).change N p : ℝ):ℂ) • u.ψ.val z

namespace Shift
variable {β : ℝ} (D : Shift u v m β)

def paired (N p q : R) := realPair (u.F p u.ψ.val) (D.out N q)
def signed (N p q : R) := (D.paired N p q - D.paired N q p)/2

private theorem point (x y : F) (a b c d β : ℝ) :
    (realPair ((a:ℂ) • x) ((b:ℂ) • y + ((β * d : ℝ):ℂ) • x) -
     realPair ((b:ℂ) • x) ((a:ℂ) • y + ((β * c : ℝ):ℂ) • x))/2 =
    β * ((a*d-c*b)/2 * ‖x‖^2) := by
  have hs : (⟪x,x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) x
  simp only [realPair,inner_smul_left,inner_add_right,inner_smul_right,
    Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.add_re,hs]
  ring

private theorem integrated (x y : State μ F) :
    Integrable (fun z => realPair (x z) (y z)) μ ∧
    (∫ z, realPair (x z) (y z) ∂μ) = realPair x y := by
  refine ⟨(L2.integrable_inner (𝕜:=ℂ) x y).re,?_⟩
  unfold realPair
  rw [L2.inner_def]
  exact integral_re (L2.integrable_inner (𝕜:=ℂ) x y)

theorem formula (h : Position u v) {N : R} (hn : Study.Pulse modes N) (p q : R) :
    Integrable (fun z => β * ((m z).skew (v z) N p q * ρ u.ψ.val z)) μ ∧
    D.signed N p q = β * ward u.ψ.val v m N p q := by
  let f (p q : R) z := realPair (u.F p u.ψ.val z) (D.out N q z)
  have hi (p q : R) : Integrable (f p q) μ ∧ (∫ z, f p q z ∂μ) = D.paired N p q :=
    integrated _ _
  have he : (fun z => (f p q z - f q p z)/2) =ᵐ[μ]
      (fun z => β * ((m z).skew (v z) N p q * ρ u.ψ.val z)) := by
    filter_upwards [h.mark p,h.mark q,D.rule N hn p,D.rule N hn q] with z hp hq hx hy
    simp only [f,hp,hq,hx,hy]
    exact point _ _ _ _ _ _ _
  refine ⟨(((hi p q).1.sub (hi q p).1).div_const 2).congr he,?_⟩
  rw [ward,← integral_const_mul,integral_congr_ae he.symm,integral_div,
    integral_sub (hi p q).1 (hi q p).1,(hi p q).2,(hi q p).2]
  rfl

theorem bracket (h : Position u v) {N : R} (hn : Study.Pulse modes N)
    (e : ∀ p q, u.form N p q = D.paired N p q) (p q : R) :
    u.form N p q = β * ward u.ψ.val v m N p q := by
  rw [←(D.formula h hn p q).2,signed,←e,←e,Study.form,Study.form,
    flip (u.hit 1 q),flip (u.hit N q)]
  ring

end Shift
end Torus
#print axioms Torus.Shift.formula
#print axioms Torus.Shift.bracket
end ADM.LapseShell
