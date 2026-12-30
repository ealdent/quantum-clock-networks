import TensorCubicCross

/-! # The analyzing basis needs just the signed rate already fixed by two free probes -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

namespace Readout
open Binary
open scoped ComplexConjugate

variable (e : Catalog) (u : ℝ)

theorem at_rate (hc : c ≠ 0) :
    onFixed e (-4*DeSitter.rate c u) 0 = onFixed e c u := by
  have h : hubble (-4*DeSitter.rate c u) = hubble c * size c u := by unfold DeSitter.rate hubble; ring
  have h' := Complex.ofReal_ne_zero.mp (rate_ne hc)
  have h₀ : size (-4*DeSitter.rate c u) 0 = 1 := by simp [size]
  have hη : eta (-4*DeSitter.rate c u) 0 = eta c u := by
    rw [eta,eta,h,h₀,if_neg (mul_ne_zero h' (size_pos c u).ne'),if_neg h',mul_one]
  have m : DeSitter.column enumeration (-4*DeSitter.rate c u) 0 = DeSitter.column enumeration c u := by
    funext i
    rw [DeSitter.column,DeSitter.column,frame,frame,hη]
    unfold DeSitter.u
    rw [h,h₀,mul_one]
  have d : DeSitter.plane enumeration (-4*DeSitter.rate c u) 0 = DeSitter.plane enumeration c u := by
    unfold DeSitter.plane
    congr 1
  have b : Torus.two e (-4*DeSitter.rate c u) 0 = Torus.two e c u := by
    funext i
    rw [Torus.two,Torus.two,Torus.one,Torus.one,d]
  have a : prepare e (-4*DeSitter.rate c u) 0 = prepare e c u := by
    unfold Torus.prepare
    congr 1
  unfold onFixed
  congr 1

theorem excited_perp (c : ℝ) (g : Triad) :
    ⟪Torus.state e c u,g.excited e c u⟫_ℂ = 0 := by
  change ⟪(Torus.state e c u).val,(g.excited e c u).val⟫_ℂ = 0
  rw [state_val,Triad.excited_val,LinearIsometryEquiv.inner_map_map,← Occupation.zero]
  apply Occupation.orthonormal.2
  intro h
  have he := g.pattern_i e
  rw [← h] at he
  exact (by decide : ((0,0):ℕ × ℕ) ≠ (1,0)) he

theorem pulse_perp (h : Bump s t f) (hc : c ≠ 0) :
    ⟪Torus.state e c u,pulse e s t c u f⟫_ℂ = 0 := by
  have hs := (Burst.weak_sum e c u _ (h.summable hc e) (Torus.state e c u))
  apply hs.unique
  convert (hasSum_zero (α:=ℂ) (β:=Ordered e)) using 1
  funext g
  rw [excited_perp]
  have hr : ⟪Torus.state e c u,g.val.opposite e c u⟫_ℂ = 0 := by
    change ⟪(Torus.state e c u).val,(g.val.opposite e c u).val⟫_ℂ = 0
    rw [state_val,Triad.opposite_val,LinearIsometryEquiv.inner_map_map,← Occupation.zero]
    apply Occupation.orthonormal.2
    intro h0
    have he := g.val.reverse_at e (g.val.i e)
    rw [← h0,g.val.pattern_i] at he
    exact (by decide : ((0,0):ℕ × ℕ) ≠ Prod.swap (1,0)) he
  rw [hr,sub_zero,mul_zero]

#print axioms at_rate
#print axioms excited_perp
#print axioms pulse_perp

end Readout

end Window

end ADM.Quantum.HJ.TensorCubic
