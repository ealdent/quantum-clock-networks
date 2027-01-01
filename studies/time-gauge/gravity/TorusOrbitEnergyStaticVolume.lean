import TorusOrbitEnergyStaticMetric

/-! # Volume and inverse metric estimates through second differences -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
open TorusModuli (Hom)
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a} {e : Hom}
  {d y z : ChartState} {x p : Coord} {i : Site} {b : Band}
open TorusSpace (R eval avg chart Point)
open Contact (partials)
open TorusAtlas (Gauge)
variable {m n k : ℕ} {f g h : ChartState → R}

variable (M : Margin u a e)
include M

theorem offset_v_taylor :
    TaylorJet s a (fun d => (Quantum.g (u.core (offset e d))).v) := by
  have h₀ := TaylorJet.at_center ((core_v_uniform M.wide).offset M)
  have h₁ := TaylorJet.at_center ((core_w_uniform M.wide).offset M)
  have hd := offset_det M
  have hv := offset_volume_small M
  have hq := TaylorJet.of_small ((hv.mul hv).mono (by decide))
  have hg := (hd.sub (TaylorJet.at_center hd.uniform)).sub hq
  apply (h₀.add ((h₁.mul hg).scale (1/2))).congr
  intro d _
  let x := Quantum.g (u.core (offset e d))
  let y := Quantum.g (u.core (offset e (ttRay 0 d)))
  rw [deviation,← g_square,← g_square]
  apply TorusSpace.eval_ext
  intro p
  have he := congrArg (eval p) y.volume
  change eval p (y.v + (1/2:ℝ) • (y.w *
    (x.v * x.v - y.v * y.v - (x.v-y.v)*(x.v-y.v)))) = eval p x.v
  simp only [map_smul,smul_eq_mul,map_mul,map_sub,map_add,map_one] at he ⊢
  linear_combination (eval p x.v - eval p y.v) * he

theorem offset_w_taylor :
    TaylorJet s a (fun d => (Quantum.g (u.core (offset e d))).w) := by
  have hw := (core_w_uniform M.wide).offset M
  have h₀ := TaylorJet.at_center hw
  have hv := offset_v_taylor M
  have hd := hv.sub (TaylorJet.at_center hv.uniform)
  have hq := TaylorJet.of_small (((hv.variation.mul hv.variation).mul hw).mono (by decide))
  apply (h₀.add ((h₀.mul h₀).mul (hq.sub hd))).congr
  intro d _
  let x := Quantum.g (u.core (offset e d))
  let y := Quantum.g (u.core (offset e (ttRay 0 d)))
  change y.w + y.w * y.w * ((x.v-y.v) * (x.v-y.v) * x.w - (x.v-y.v)) = x.w
  apply TorusSpace.eval_ext
  intro p
  have hx := congrArg (eval p) x.volume
  have hy := congrArg (eval p) y.volume
  simp only [map_add,map_sub,map_mul,map_one] at hx hy ⊢
  linear_combination ((eval p y.w)^2*(eval p x.v-2*eval p y.v)) * hx +
    (eval p x.w * (eval p y.v*eval p y.w+1) - eval p y.w) * hy

theorem offset_b_taylor (i j : I) :
    TaylorJet s a (fun d => (Quantum.g (u.core (offset e d))).b i j) := by
  refine ((offset_w_taylor M).mul (offset_w_taylor M)).mul
    (g:=fun d => cof (Quantum.g (u.core (offset e d))).q i j) ?_
  have hq := offset_q_taylor M
  fin_cases i <;> fin_cases j <;> simp [cof] <;>
    exact ((hq _ _).mul (hq _ _)).sub ((hq _ _).mul (hq _ _))

#print axioms offset_v_taylor
#print axioms offset_w_taylor
#print axioms offset_b_taylor
end ADM.Quantum.Osgood
