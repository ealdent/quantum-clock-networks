import GowdyOperatorContinuity

/-!
# Differentiating the actual finite-site quadratic operators
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Physical Product Renorm
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

open UV (freq freq_pos)

variable {k s a t : ℝ}

theorem energy_deriv (hk : 0 < k) (s : ℝ) (ha : 0 < a) (ht : 0 < t) (f : Packet) :
    HasDerivAt (fun u => Packet.energy (integrated k s a u) f)
      (Packet.energy (raw k s t) f) t := by
  have h₁ := primitive_deriv (f := fun u => (raw k s u).xx)
    (fun _ hu => (raw_continuous hk s hu).1) ha ht
  have h₂ := primitive_deriv (f := fun u => (raw k s u).sym)
    (fun _ hu => (raw_continuous hk s hu).2.1) ha ht
  have h₃ := primitive_deriv (f := fun u => (raw k s u).pp)
    (fun _ hu => (raw_continuous hk s hu).2.2) ha ht
  simp only [Packet.energy_action]
  exact ((h₁.ofReal_comp.smul_const f.Q.Q.read).add
    (h₂.ofReal_comp.smul_const (f.P.Q.read + f.Q.P.read))).add
      (h₃.ofReal_comp.smul_const f.P.P.read)

theorem site_deriv (hk : 0 < k) (s : ℝ) (ha : 0 < a) (ht : 0 < t) (z : Label) :
    HasDerivAt (fun u => siteEnergy (integrated k s a u) (integratedCounter k a u) z)
      (siteEnergy (raw k s t) (counter k t) z) t := by
  have h := energy_deriv hk s ha ht
  have h₁ := ((slot₁ (W z.r z.s Weyl.vacuum)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (h (.atom z.q z.p))
  have h₂ := ((slot₂ (W z.q z.p Weyl.vacuum)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (h (.atom z.r z.s))
  have hc := primitive_deriv (f := counter k) (fun _ hu => counter_continuous hk hu) ha ht
  exact (h₁.add h₂).sub ((hc.ofReal_comp.const_mul 2).smul_const (coherent z))

def rateTerm (s t : ℝ) (w : Modes) (i : ℕ) :=
  localAct (raw (freq i) s t) (counter (freq i) t) w i

theorem contribution_deriv (s : ℝ) (ha : 0 < a) (ht : 0 < t) (w : Modes) (i : ℕ) :
    HasDerivAt (fun u => contribution s a u w i) (rateTerm s t w i) t :=
  ((slot (pack w) i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (site_deriv (freq_pos i) s ha ht (w.val i))

def tracePart (F : Form) (c : ℝ) := 2 * ((F.mean - c : ℝ):ℂ)

theorem tracePart_deriv (hk : 0 < k) (s : ℝ) (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun u => tracePart (integrated k s a u) (integratedCounter k a u))
      (tracePart (raw k s t) (counter k t)) t := by
  have hm := primitive_deriv (f := fun u => (raw k s u).mean)
    (fun _ hu => mean_continuous hk s hu) ha ht
  have hc := primitive_deriv (f := counter k) (fun _ hu => counter_continuous hk hu) ha ht
  refine ((hm.sub hc).ofReal_comp.const_mul 2).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  rw [tracePart,integrated_mean hk s ha hu]
  rfl

def residual (x : test) (w : Modes) (i : ℕ) (F : Form) (c : ℝ) :=
  ⟪x.val.val,localAct F c w i⟫_ℂ - tracePart F c * ⟪x.val.val,gen w⟫_ℂ

theorem residual_zero {x : test} {w : Modes} {i : ℕ} (hx : EmptyAt x i)
    (hw : w.val i = origin) (F : Form) (c : ℝ) : residual x w i F c = 0 := by
  have h : ⟪x.val.val,burst w i⟫_ℂ = 0 := by
    rw [←inner_conj_symm,odd_even (reflect_burst w i) hx.even,map_zero]
  rw [residual,vacant_action F c w i hw,inner_add_right,inner_smul_right,inner_smul_right,
    h,mul_zero,add_zero,tracePart,sub_self]

theorem residual_deriv (s : ℝ) (ha : 0 < a) (ht : 0 < t) (x : test) (w : Modes) (i : ℕ) :
    HasDerivAt (fun u => residual x w i (integrated (freq i) s a u)
      (integratedCounter (freq i) a u)) (residual x w i (raw (freq i) s t) (counter (freq i) t)) t :=
  (((innerSL ℂ x.val.val).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (contribution_deriv s ha ht w i)).sub
      ((tracePart_deriv (freq_pos i) s ha ht).mul_const ⟪x.val.val,gen w⟫_ℂ)

#print axioms energy_deriv
#print axioms site_deriv
#print axioms contribution_deriv
#print axioms tracePart_deriv
#print axioms residual_zero
#print axioms residual_deriv
end ADM.Gowdy.Operator
