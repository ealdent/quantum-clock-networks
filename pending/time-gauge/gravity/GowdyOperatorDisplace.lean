import GowdyOperatorPath

/-!
# Finite displacement and exact transport of the ultraviolet tail
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Product Physical Renorm Finset
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

open UV (freq freq_pos)

def displacement (w : Modes) (N : ℕ) := cutoff Position₂.h (fun i => W₂ (w.val i)) N

theorem displacement_slot (w : Modes) (N : ℕ) (hN : ∀ i ≥ N, w.val i = origin)
    (i : ℕ) (hi : N ≤ i) (v : H₂) :
    displacement w N (slot (pack rest) i v) = slot (pack w) i v := by
  rw [displacement,slot_apply,slot_apply,pack_rest,cutoff_ket]
  apply congrArg ket
  apply Subtype.ext
  funext j
  rw [change_apply]
  by_cases h : j = i
  · subst j
    simp [fill,not_lt.mpr hi]
  · by_cases hj : j < N
    · simp only [mem_range,if_pos hj,fill,if_neg h]
      exact W₂_vacuum _
    · simp only [mem_range,if_neg hj,fill,if_neg h]
      exact (vacant w j (hN j (le_of_not_gt hj))).symm

theorem displacement_local (w : Modes) (N : ℕ) (hN : ∀ i ≥ N, w.val i = origin)
    (i : ℕ) (hi : N ≤ i) (F : Form) (c : ℝ) :
    displacement w N (localAct F c rest i) = localAct F c w i := by
  rw [localAct,localAct,displacement_slot w N hN i hi,hN i hi]
  rfl

theorem displace_action (A : Prescription) (w : Modes) (N : ℕ)
    (hN : ∀ i ≥ N, w.val i = origin) :
    A.act w = displacement w N (A.act rest) +
      ∑ i ∈ range N, (A.term w i - displacement w N (A.term rest i)) := by
  let U := (displacement w N).toContinuousLinearEquiv.toContinuousLinearMap
  have h := (A.term_sum w).hasSum.sub ((A.term_sum rest).hasSum.mapL U)
  change HasSum (fun i => A.term w i - displacement w N (A.term rest i))
    (A.act w - displacement w N (A.act rest)) at h
  rw [add_comm,←sub_eq_iff_eq_add,←h.tsum_eq]
  refine tsum_eq_sum fun i hi => ?_
  rw [mem_range,not_lt] at hi
  exact sub_eq_zero.mpr (displacement_local w N hN i hi _ _).symm

variable {s a t k : ℝ}

theorem integrated_continuous (hk : 0 < k) (s : ℝ) (ha : 0 < a) (ht : 0 < t) :
    ContinuousAt (fun u => (integrated k s a u).xx) t ∧
    ContinuousAt (fun u => (integrated k s a u).sym) t ∧
    ContinuousAt (fun u => (integrated k s a u).pp) t ∧
    ContinuousAt (fun u => integratedCounter k a u) t :=
  ⟨(primitive_deriv (f := fun u => (raw k s u).xx)
      (fun _ hu => (raw_continuous hk s hu).1) ha ht).continuousAt,
    (primitive_deriv (f := fun u => (raw k s u).sym)
      (fun _ hu => (raw_continuous hk s hu).2.1) ha ht).continuousAt,
    (primitive_deriv (f := fun u => (raw k s u).pp)
      (fun _ hu => (raw_continuous hk s hu).2.2) ha ht).continuousAt,
    (primitive_deriv (f := counter k) (fun _ hu => counter_continuous hk hu) ha ht).continuousAt⟩

theorem energy_continuous (hk : 0 < k) (s : ℝ) (ha : 0 < a) (ht : 0 < t) (f : Packet) :
    ContinuousAt (fun u => Packet.energy (integrated k s a u) f) t := by
  obtain ⟨hx,hy,hz,_⟩ := integrated_continuous hk s ha ht
  simp only [Packet.energy_action]
  exact (((Complex.continuous_ofReal.continuousAt.comp hx).smul continuousAt_const).add
    ((Complex.continuous_ofReal.continuousAt.comp hy).smul continuousAt_const)).add
      ((Complex.continuous_ofReal.continuousAt.comp hz).smul continuousAt_const)

theorem site_continuous (hk : 0 < k) (s : ℝ) (ha : 0 < a) (ht : 0 < t) (z : Label) :
    ContinuousAt (fun u => siteEnergy (integrated k s a u) (integratedCounter k a u) z) t := by
  have h := energy_continuous hk s ha ht
  have h₁ := (slot₁ (W z.r z.s Weyl.vacuum)).continuous.continuousAt.comp (h (.atom z.q z.p))
  have h₂ := (slot₂ (W z.q z.p Weyl.vacuum)).continuous.continuousAt.comp (h (.atom z.r z.s))
  have hc := Complex.continuous_ofReal.continuousAt.comp (integrated_continuous hk s ha ht).2.2.2
  exact (h₁.add h₂).sub ((continuousAt_const.mul hc).smul continuousAt_const)

def contribution (s a t : ℝ) (w : Modes) (i : ℕ) :=
  localAct (integrated (freq i) s a t) (integratedCounter (freq i) a t) w i

theorem contribution_continuous (s : ℝ) (ha : 0 < a) (ht : 0 < t) (w : Modes) (i : ℕ) :
    ContinuousAt (fun u => contribution s a u w i) t :=
  (slot (pack w) i).continuous.continuousAt.comp
    (site_continuous (freq_pos i) s ha ht (w.val i))

#print axioms displacement_slot
#print axioms displacement_local
#print axioms displace_action
#print axioms integrated_continuous
#print axioms energy_continuous
#print axioms site_continuous
#print axioms contribution_continuous
end ADM.Gowdy.Operator
