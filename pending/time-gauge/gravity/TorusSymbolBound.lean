import TorusSymbolNorm

/-! # A summable envelope for every residual charge on the chart -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.SymbolTest
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open TorusAtlas (Coord Atlas Ball State)
open LatticeAtlas (envelope coefficient)
open Charge (wave axis_le_wave)
open Cost (weight_sum envelope_pair)
open Chart (canonical)
variable {s c t : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

def cutoff (t : ℝ) (i : Site) := (2*t^2)*(wave i^2 * LatticeAtlas.envelope (idx i 0)^2)

theorem cutoff_nonneg (t : ℝ) (i : Site) : 0 ≤ cutoff t i := by unfold cutoff; positivity

theorem cutoff_sum (t : ℝ) : Summable (cutoff t) := weight_sum.mul_left (2*t^2)

theorem controlled (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (hd : Ball s t d) (j : I) (i : Site) :
    |paired (canonical b ρ d.2.1 d.2.2) j i| ≤ cutoff t i := by
  have hw : 1 ≤ wave i := TensorForm.K_ge_one (idx i 0)
  have hk := (axis_le_wave i j).trans (le_self_pow₀ hw (show (2:ℕ) ≠ 0 by decide))
  have ht := hd.radius
  have hq : ‖d.2.1.2‖ < t := hd.old.x
  have hp : ‖d.2.2.2‖ < t := hd.old.p
  have h (x : LatticeAtlas.Sequence) (hx : ‖x‖ < t) (r : Fin 2) :
      |coefficient x (idx i r)| ≤ LatticeAtlas.envelope (idx i 0) * t := by
    have he : LatticeAtlas.envelope (idx i r) = LatticeAtlas.envelope (idx i 0) := by
      fin_cases r
      · rfl
      · exact envelope_pair i
    rw [coefficient,he,abs_mul,abs_of_pos (LatticeAtlas.envelope_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (LatticeAtlas.envelope_pos _).le
    rw [← Real.norm_eq_abs]
    exact (x.norm_coe_le_norm _).trans hx.le
  rw [Chart.paired_eq,abs_neg,abs_mul,LatticeCharge.angular]
  refine (mul_le_mul hk ?_ (abs_nonneg _) (sq_nonneg _)).trans
    (le_of_eq (show wave i ^ 2 *
      ((LatticeAtlas.envelope (idx i 0)*t)*(LatticeAtlas.envelope (idx i 0)*t) +
       (LatticeAtlas.envelope (idx i 0)*t)*(LatticeAtlas.envelope (idx i 0)*t)) = cutoff t i by unfold cutoff; ring))
  refine (abs_sub_le _ 0 _).trans ?_
  rw [sub_zero,zero_sub,abs_neg,abs_mul,abs_mul]
  have he := LatticeAtlas.envelope_pos (idx i 0)
  exact add_le_add (mul_le_mul (h _ hq 0) (h _ hp 1) (abs_nonneg _) (by positivity))
    (mul_le_mul (h _ hq 1) (h _ hp 0) (abs_nonneg _) (by positivity))

#print axioms cutoff_sum
#print axioms controlled

end ADM.Quantum.AntiWick.Infinite.Packet.SymbolTest
