import ShapeProfiles

/-! Taking a positive square root halves the infinitesimal density weight. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology


private theorem root_square {f : R} (hf : Positive f) : Two.root f * Two.root f = f := by
  apply eval_ext
  intro x
  rw [map_mul,Two.root_at hf,← sq,Real.sq_sqrt (hf x).le]

theorem root_variation {F : ℝ → R} {f d : R} (h : Variation F f) (p : Positive (F 0))
    (hd : 2 * Two.root (F 0) * d = f) : Variation (fun t => Two.root (F t)) d := by
  have hi := h.invSqrt (G := fun t => Density.rootInv (F t)) p
    ((h.positive p).mono fun t ht => Density.root_eval ht)
  let v := f * Density.rootInv (F 0) +
    F 0 * (((-1/2:ℝ) • (Density.rootInv (F 0) ^ 3)) * f)
  have hv : Variation (fun t => Two.root (F t)) v := h.mul hi
  have hs : Variation F (v * Two.root (F 0) + Two.root (F 0) * v) :=
    (hv.mul hv).congr ((h.positive p).mono fun _ hp => root_square hp)
  have he : v = d := by
    apply eval_ext
    intro x
    have e := (hs.pointwise x).unique (h.pointwise x)
    rw [← hd,map_add,map_mul,map_mul,map_mul,map_mul,map_ofNat] at e
    exact mul_left_cancel₀ (root_pos p x).ne' (by linarith)
  rwa [← he]

theorem root_fixed {F : ℝ → R} (h : Variation F 0) (p : Positive (F 0)) :
    Variation (fun t => Two.root (F t)) 0 :=
  root_variation h p (mul_zero _)

theorem root_rate {F : ℝ → R} (X : Vec R) (w : ℝ)
    (h : Variation F (Half.rate w X (F 0))) (p : Positive (F 0)) :
    Variation (fun t => Two.root (F t)) (Half.rate (w/2) X (Two.root (F 0))) := by
  apply root_variation h p
  have e := congrArg (chart.dir X) (root_square p)
  rw [Electric.Chart.dir_mul] at e
  rw [Half.rate,Half.rate,← e]
  apply eval_ext
  intro x
  have hs := congrArg (eval x) (root_square p)
  rw [map_mul] at hs
  simp only [map_mul,map_add,map_smul,smul_eq_mul,map_ofNat]
  rw [← hs]
  ring

#print axioms root_variation
#print axioms root_rate
end ADM.Quantum.ShapeTime
