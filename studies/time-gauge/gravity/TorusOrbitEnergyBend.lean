import TorusOrbitEnergyComplement

/-! # The gauge forcing is transverse traceless at first order -/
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
open TorusSpace (R eval avg chart Point)
open Contact (partials)
open TorusAtlas (Gauge)
variable {a s c : ℝ} {u : Atlas s c} {w : Window u a}
  {m n k : ℕ} {f g h : ChartState → R}


open TorusMetric (normal bend drift)
def freeBend (u : Atlas s c) (d : ChartState) := (2:ℝ) • bareTensor u d

theorem normal_error (w : Window u a) (i j : I) :
    JetBound s a 13 (fun d => TorusMetric.normal (Quantum.g (u.core d)).q (u.P d) i j - freeBend u d i j) := by
  have h := ((bend_lower w i j).mono (show 13 ≤ 14 by decide)).add (Z_small w i j)
  apply ((h.scale 2).sub ((P_trace w).mul (core_q_uniform w i j))).congr
  intro d _
  simp only [TorusMetric.normal,freeBend,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have he : u.P d i j = bareTensor u d i j + u.Z d i j := rfl
  rw [he,← sub_sub,sub_add_cancel]
  rw [smul_sub]
  abel

theorem bend_error (w : Window u a) (i j : I) :
    JetBound s a 13 (fun d => bend (u.core d) (u.P d) i j - freeBend u d i j) := by
  have h := (core_w_uniform w).mul (normal_error w i j)
  have k := (core_w_small w).mul (((bare_small w i j).scale 2).mono (show 0 ≤ 7 by decide))
  apply (h.add k).congr
  intro d _
  simp only [bend,freeBend,Pi.smul_apply,smul_eq_mul]
  ring

def freeDrift (u : Atlas s c) (d : ChartState) := exp (-d.1) • freeBend u d

theorem freeDrift_free (u : Atlas s c) (d : ChartState) :
    LatticeAtlas.Free (freeDrift u d) := ((bare_free u d).scale _).scale _

theorem drift_error (w : Window u a) (i j : I) :
    JetBound s a 13 (fun d => drift d.1 (u.core d) (u.P d) i j - freeDrift u d i j) := by
  simpa only [freeDrift,drift,Pi.smul_apply,neg_one_mul,smul_sub] using
    (bend_error w i j).exp (-1)

theorem drift_linear (w : Window u a) (i j : I) :
    JetBound s a 7 (fun d => freeDrift u d i j) := by
  simpa only [freeDrift,freeBend,Pi.smul_apply,neg_one_mul] using
    ((bare_small w i j).scale 2).exp (-1)

theorem drift_small (w : Window u a) (i j : I) :
    JetBound s a 7 (fun d => drift d.1 (u.core d) (u.P d) i j) :=
  ((((drift_error w i j).mono (show 7 ≤ 13 by decide)).add
    (drift_linear w i j))).congr (fun _ _ => sub_add_cancel _ _)

#print axioms normal_error
#print axioms bend_error
#print axioms drift_error
#print axioms drift_small
end ADM.Quantum.Osgood
