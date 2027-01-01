import GowdyCrossADMExact

/-! # The integrated Hamiltonian vector field

The first variation is paired with the actual radial velocities, including
the negative derivative of the global conjugate momentum. The length
coordinate is constant along the radius.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Canonical
open Cauchy Real
open ArealReduction (piAt)
open ArealCharge (line)
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

def radialPair (ε L R : ℝ) (φ ψ : Field) (e k : Data) :=
  ∫ x in 0..2*π,
    dt (ArealCanonical.position L φ) (R,x) * e.p x -
    dt (ArealCanonical.momentum ε L φ) (R,x) * e.g x +
    dt (shapeAt L ψ) (R,x) * k.p x -
    dt (impulseAt ε L φ ψ) (R,x) * k.g x

variable {L R ε : ℝ} {φ ψ γ : Field} {d j e k : Data}

theorem Slice.evolves (s : Slice ε L R φ ψ d j)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R)
    (hφ : Regular φ) (hψ : Regular ψ) (he : Equations φ ψ γ) (x : ℝ) :
    EvolvesAt ε L R φ ψ d j x := by
  have h := he (R/L,x) (div_pos hR hL)
  exact (s.hamilton_iff hε hL hR hφ hψ x).mpr ⟨h.1,h.2.1⟩

theorem velocity_eq_radial (h : ∀ x, EvolvesAt ε L R φ ψ d j x) (e k : Data) :
    velocityPair ε L R d j e k = radialPair ε L R φ ψ e k := by
  rw [velocityPair,← intervalIntegral.integral_const_mul,radialPair]
  refine intervalIntegral.integral_congr fun x _ => ?_
  obtain ⟨hq,hp,hy,hm⟩ := h x
  simp only [dt,hq.deriv,hp.deriv,hy.deriv,hm.deriv,pairing]
  ring

theorem Slice.actual_deriv (s : Slice ε L R φ ψ d j)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R)
    (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hγ : Smooth2 γ)
    (he : Equations φ ψ γ) (hf : Periodic φ) (hh : Periodic ψ)
    (hu : e.Circle) (hv : k.Circle) (dl : ℝ) :
    HasDerivAt (fun t => energyAt ε R (line d e t) (line j k t) (log L + t*dl))
      (-deriv (piAt ε L φ γ) R * dl + radialPair ε L R φ ψ e k) 0 := by
  obtain ⟨hd,hj⟩ := s.circle hL hR hf hh
  have hz := first_variation hL hR hd hj hu hv ε dl
  rw [velocity_eq_radial (s.evolves hε hL hR hφ.regular hψ.regular he)] at hz
  rw [(s.backreaction hε hL hR hφ hγ he hf).deriv,neg_neg]
  exact hz

theorem physical_generator (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R)
    (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hγ : Smooth2 γ)
    (he : Equations φ ψ γ) (hf : Periodic φ) (hh : Periodic ψ) (hg : Periodic γ) :
    ∃ d j, Slice ε L R φ ψ d j ∧ d.Circle ∧ j.Circle ∧
      translation d j = 0 ∧ (∀ x, EvolvesAt ε L R φ ψ d j x) ∧
      HasDerivAt (piAt ε L φ γ) (-deriv (energyAt ε R d j) (log L)) R ∧
      ∀ e k : Data, e.Circle → k.Circle → ∀ dl : ℝ,
        HasDerivAt (fun t => energyAt ε R (line d e t) (line j k t) (log L + t*dl))
          (-deriv (piAt ε L φ γ) R * dl + radialPair ε L R φ ψ e k) 0 := by
  have s := slice_data ε hL hR hφ hψ
  obtain ⟨hd,hj⟩ := s.circle hL hR hf hh
  exact ⟨_,_,s,hd,hj,s.translation_zero hL hR hφ.regular hγ.regular he hf hg,
    s.evolves hε hL hR hφ.regular hψ.regular he,s.backreaction hε hL hR hφ hγ he hf,
    fun _ _ hu hv => s.actual_deriv hε hL hR hφ hψ hγ he hf hh hu hv⟩

#print axioms radialPair
#print axioms Slice.evolves
#print axioms velocity_eq_radial
#print axioms Slice.actual_deriv
#print axioms physical_generator
end ADM.Gowdy.Cross.Canonical
