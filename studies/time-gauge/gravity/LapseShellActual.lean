import LapseShellMixedPair

/-! # The single tested commutator, in the geometric normalization -/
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

namespace Face
variable {d : ℕ} {f : Face d}


open Wheeler
variable {β κ : ℝ}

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


theorem bracket_of_output (h : Probe f u v)
    (out : Fin d → R → State μ F) (tail : Fin d → Ω → F)
    (hr : ∀ i p, ∀ᵐ z ∂μ, out i p z = ((v z).A p:ℂ) • tail i z +
      ((β * f.change (m z) i p : ℝ):ℂ) • u.ψ.val z)
    (hh : ∀ i p q, f.pulses.form u i p q = realPair (u.F p u.ψ.val) (out i q)) :
    f.Bracket u v m β := by
  intro i p q
  let a (p q : R) z := realPair (u.F p u.ψ.val z) (out i q z)
  have hi (p q : R) : Integrable (a p q) μ ∧ (∫ z, a p q z ∂μ) = f.pulses.form u i p q := by
    rw [hh]
    exact integrated _ _
  have he : (fun z => (a p q z - a q p z)/2) =ᵐ[μ]
      (fun z => β * (f.skew (v z) (m z) i p q * ρ u.ψ.val z)) := by
    filter_upwards [h.mark p,h.mark q,hr i p,hr i q] with z hp hq hx hy
    simp only [a,hp,hq,hx,hy]
    exact point _ _ _ _ _ _ _
  rw [spatial,← integral_const_mul,integral_congr_ae he.symm,integral_div,
    integral_sub (hi p q).1 (hi q p).1,(hi p q).2,(hi q p).2,Cayley.form,Cayley.form,
    flip (u.hit f.pulses.L q),flip (u.hit (f.pulses.M i) q)]
  ring

/-- Only the two specified normal operators are needed. The spatial
output is given by its action on the volume probes, not on the full core.
All equalities of double commutators on the right are weak tests. -/
theorem pair_ADM (σ : Ω → Q) {T : Set u.D} (hx : u.ψ.val ≠ 0)
    (h : Probe line u (Smooth.vol ∘ σ))
    (hv : Integrable (fun z => Motion.L (g (σ z)).v ^ 2 * ρ u.ψ.val z) μ)
    (hd : ∀ N, line.pulses.pulse N →
      Integrable (fun z => Motion.L (g (σ z)).v ^ 2 * ρ (u.H N u.ψ) z) μ)
    (hj : Integrable (fun z => Motion.L (component (σ z))^2 * ρ u.ψ.val z) μ)
    (hκ : κ ≠ 0) (hs : Sym u) (ht : RealCyclic u T) (h₂ : Matches u T)
    (hk : ∀ p, u.mixed L₀ p ⟨u.F p u.ψ.val,u.keeps p⟩ =
      κ * (∫ z, -2 * avg (Symbol.contract (volumeCovector (σ z) p)
        (Symbol.A (g (σ z)) L₀ (volumeCovector (σ z) p))) * ρ u.ψ.val z ∂μ))
    (out : R → State μ F) (tail : Ω → F)
    (hr : ∀ p, ∀ᵐ z ∂μ, out p z =
      (region.calculus.value (σ z) (smearedVolume p):ℂ) • tail z +
      ((β * region.calculus.value (σ z) ((deform L₀ M₀).S (smearedVolume p)):ℝ):ℂ)
        • u.ψ.val z)
    (hh : ∀ p q, realPair (u.hit L₀ p) (u.hit M₀ q) -
      realPair (u.hit M₀ p) (u.hit L₀ q) = realPair (u.F p u.ψ.val) (out q)) : False := by
  refine pair_real (B:=inverse ∘ σ) (m:=Smooth.weight ∘ σ) (β:=β)
    hx h (fun z => line.primary_ADM (σ z)) hv hd (fun z => column_ADM (σ z))
    hj hκ hs ?_ ht h₂ ?_
  · intro p
    rw [hk]
    simp_rw [Smooth.double,mul_assoc L₀,mul_assoc (3/4:ℝ),integral_const_mul]
    simp only [Function.comp_apply]
    ring
  · refine bracket_of_output h (fun _ => out) (fun _ => tail) ?_ ?_
    · intro i p
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      have he := hr p
      unfold L₀ M₀ at he
      simpa only [Smooth.read,change_ADM,Function.comp_apply] using he
    · intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact hh

end Face
end Torus
#print axioms Torus.Face.bracket_of_output
#print axioms Torus.Face.pair_ADM
end ADM.LapseShell
