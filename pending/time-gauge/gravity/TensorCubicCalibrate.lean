import TensorCubicHistory

/-! # Operational clock calibration and the remaining exact ambiguity -/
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

namespace Scale
variable {d u v : ℝ} {p : ℝ → ℂ}

structure Peak (f : ℝ → ℂ) (H : ℝ) : Prop where
  bound : ∀ x, ‖f x‖ ≤ H
  attains : ∃ x, ‖f x‖ = H

theorem Map.calibrate (L : Map c d) (he : f = L.pull p) {H : ℝ} (hH : 0 < H)
    (hf : Peak f H) (hp : Peak p H) : L.a = 1 := by
  have ha := L.positive
  have h (r : ℝ) : ‖f r‖ * L.a = ‖p (L.atTime r)‖ := by
    rw [he,pull,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,
      div_mul_cancel₀ _ ha.ne']
  obtain ⟨x,hx⟩ := hf.attains
  obtain ⟨y,hy⟩ := hp.attains
  apply mul_left_cancel₀ hH.ne'
  rw [mul_one]
  apply le_antisymm
  · calc
      H*L.a = ‖p (L.atTime x)‖ := by rw [← h,hx]
      _ ≤ H := hp.bound _
  · calc
      H = ‖f (L.inverse y)‖ * L.a := by rw [h,L.right_inv,hy]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hf.bound _) ha.le

variable {e : Catalog} {Y Z : ℝ → fixed e}

/-- Three probes at one fixed site at zero coupling and the four-event
response derivatives per triple, all at the output. -/
def Same (e : Catalog) (Y Z : ℝ → fixed e) :=
  Torus.probeRate e (Y 0) 0 = Torus.probeRate e (Z 0) 0 ∧ record e Y = record e Z

theorem same_iff (h : History s t f) (k : History u v p) (hc : c ≠ 0) (hd : d ≠ 0)
    (hy : Trials e s t c f Y) (hz : Trials e u v d p Z) :
    Same e Y Z ↔ ∃ L : Map c d, L.atTime t = v ∧ f = L.pull p := by
  unfold Same
  rw [hy.start,hz.start,Torus.signed_rate,Torus.signed_rate]
  constructor
  · rintro ⟨he,hr⟩
    obtain ⟨L,hL⟩ := Scale.align he.symm
    subst v
    refine ⟨L,rfl,(L.match_iff h k hc hd e).mp ?_⟩
    intro g
    rw [← hy.read hc,← hz.read hd,hr]
  · rintro ⟨L,rfl,he⟩
    refine ⟨(L.equal_rate t).symm,?_⟩
    funext g
    rw [hy.read hc,hz.read hd]
    exact (L.match_iff h k hc hd e).mpr he g

theorem calibrated (h : History s t f) (k : History u v p) (hc : c ≠ 0) (hd : d ≠ 0)
    (hy : Trials e s t c f Y) (hz : Trials e u v d p Z)
    {H : ℝ} (hH : 0 < H) (hf : Peak f H) (hp : Peak p H) :
    Same e Y Z ↔ c = d ∧ t = v ∧ f = p := by
  rw [same_iff h k hc hd hy hz]
  constructor
  · rintro ⟨L,hL,he⟩
    have ha := L.calibrate he hH hf hp
    obtain ⟨cd,hid⟩ := L.rigid ha hc
    refine ⟨cd,(hid t).symm.trans hL,?_⟩
    funext r
    rw [he,Map.pull,ha,hid,Complex.ofReal_one,div_one]
  · rintro ⟨rfl,rfl,rfl⟩
    let L : Map c c := ⟨1,0,zero_lt_one,mul_one _,by simp [size]⟩
    have hid := (L.rigid rfl hc).2
    refine ⟨L,hid t,?_⟩
    funext r
    rw [Map.pull,hid,show L.a = 1 from rfl,Complex.ofReal_one,div_one]

#print axioms Map.calibrate
#print axioms same_iff
#print axioms calibrated

end Scale

end Readout

end Window

end ADM.Quantum.HJ.TensorCubic
