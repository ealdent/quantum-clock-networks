import LapseShellShift
import LapseShellGeometry

/-! # A fixed-lapse obstruction to a positive metric representation

These conclusions use a single nonzero state. Neither H(N) H(M) nor the
action of a normal operator on a spatial generator is needed.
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

/-- No weak bracket with the prescribed spatial Leibniz rule, under
locality of the volume velocity. -/
theorem no_bracket (hx : u.ψ.val ≠ 0) (h : Position u v)
    (hv : Integrable (fun z => (v z).bound^2 * ρ u.ψ.val z) μ)
    (hd : ∀ N, Study.Pulse modes N →
      Integrable (fun z => (v z).bound^2 * ρ (u.H N u.ψ) z) μ)
    (hs : u.Symmetric modes) {κ : ℝ} (hκ : κ ≠ 0) (hk : Position.Symbol κ u v)
    (hl : u.Local modes) (hw : Moment u.ψ.val v m) {β : ℝ} (D : Shift u v m β)
    (hh : ∀ N, Study.Pulse modes N → ∀ p q, u.form N p q = D.paired N p q) : False := by
  obtain ⟨k,i,N,p,q,hN,_,_,he⟩ := (fixed_lapse hx h hv hd hs hκ hk hl hw β 0).exists
  have hp : Study.Pulse modes N := .inr ⟨i,hN⟩
  rw [D.bracket h hp (hh N hp),sub_self,abs_zero,zero_mul] at he
  exact lt_irrefl _ he

/-- Mixed double commutators suffice on the real cyclic sector. -/
theorem no_real (hx : u.ψ.val ≠ 0) (h : Position u v)
    (hv : Integrable (fun z => (v z).bound^2 * ρ u.ψ.val z) μ)
    (hd : ∀ N, Study.Pulse modes N →
      Integrable (fun z => (v z).bound^2 * ρ (u.H N u.ψ) z) μ)
    (hs : u.Symmetric modes) {κ : ℝ} (hκ : κ ≠ 0) (hk : Position.Symbol κ u v)
    {T : Set u.D} (hm : u.Matches modes T)
    (hr : ∀ N, Study.Pulse modes N → ∀ p,
      u.velocity N p - u.velocity 1 (N*p) ∈ closure (Subtype.val '' T))
    (ha : ∀ p q, u.velocity 1 (p+q) = u.velocity 1 p + u.velocity 1 q)
    (hw : Moment u.ψ.val v m) {β : ℝ} (D : Shift u v m β)
    (hh : ∀ N, Study.Pulse modes N → ∀ p q, u.form N p q = D.paired N p q) : False :=
  no_bracket hx h hv hd hs hκ hk
    (u.local_of_mixed modes hs hm (u.separates_of_closure modes hr) ha) hw D hh

namespace Smooth
open Wheeler
/-- Coefficients are the exact ADM volume covectors, their actual kinetic contraction
and the field-dependent metric shift. Only the sample map to Q is supplied. -/
theorem no_ADM (σ : Ω → Q) (hx : u.ψ.val ≠ 0)
    (h : Position u (vol ∘ σ))
    (hv : Integrable (fun z => Motion.L (g (σ z)).v ^ 2 * ρ u.ψ.val z) μ)
    (hd : ∀ N, Study.Pulse modes N →
      Integrable (fun z => Motion.L (g (σ z)).v ^ 2 * ρ (u.H N u.ψ) z) μ)
    (hs : u.Symmetric modes) {κ : ℝ} (hκ : κ ≠ 0)
    (hk : ∀ p, u.mixed 1 p ⟨u.F p u.ψ.val,u.keeps p⟩ =
      κ * (∫ z, -2 * avg (Symbol.contract (volumeCovector (σ z) p)
        (Symbol.A (g (σ z)) 1 (volumeCovector (σ z) p))) * ρ u.ψ.val z ∂μ))
    (hl : u.Local modes)
    (hw : Moment u.ψ.val (vol ∘ σ) (weight ∘ σ))
    {β : ℝ} (out : R → R → State μ F) (tail : R → Ω → F)
    (hr : ∀ N, Study.Pulse modes N → ∀ p, ∀ᵐ z ∂μ,
      out N p z = (region.calculus.value (σ z) (smearedVolume p):ℂ) • tail N z +
      ((β * region.calculus.value (σ z) ((deform 1 N).S (smearedVolume p)):ℝ):ℂ)
        • u.ψ.val z)
    (hh : ∀ N, Study.Pulse modes N → ∀ p q,
      u.form N p q = realPair (u.F p u.ψ.val) (out N q)) : False := by
  let D : Shift u (vol ∘ σ) (weight ∘ σ) β := ⟨out,tail,by
    intro N hN p
    simpa only [read,change,Function.comp_apply] using hr N hN p⟩
  refine no_bracket hx h hv hd hs hκ ?_ hl hw D hh
  intro p
  rw [hk]
  simp_rw [double,one_mul,mul_assoc (3/4:ℝ),integral_const_mul]
  simp only [Function.comp_apply]
  ring

end Smooth
end Torus
#print axioms Torus.no_bracket
#print axioms Torus.no_real
#print axioms Torus.Smooth.no_ADM
end ADM.LapseShell
