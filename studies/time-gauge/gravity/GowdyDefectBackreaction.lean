import GowdyDefectTrace

/-! # The four-metric derivative defect is the effective Einstein tensor -/
noncomputable section
namespace ADM.Gowdy.Defect
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 215000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 1250000
set_option maxRecDepth 2300


variable (A : ℝ) (i j a : Four) {z : Point}

/-- The diagonal of g∞⁻¹(∂ᵢgₙ − ∂ᵢg∞). No other entries occur. -/
def relative (n : ℕ) (p : Point) (i a : Four) :=
  inverse (low A).q (effective A) a a p *
    (partialD i (metric (phi A n) (gamma A n) a a) p -
     partialD i (metric (low A).q (effective A) a a) p)

def lead (n : ℕ) (p : Point) (i a : Four) :=
  rates (phi A n) (gamma A n) i a p - rates (low A).q (effective A) i a p

def source (n : ℕ) (i j : Four) (p : Point) :=
  tracePair (relative A n p i) (relative A n p j)

theorem relative_cont (n : ℕ) :
    ContinuousOn (fun p => relative A n p i a) halfPlane := by
  have h := diagonal_smooth (low A).smooth_q (effective_smooth A) a
  have H := diagonal_smooth (smooth_phi A n) (smooth_gamma A n) a
  simp only [relative,inverse,metric,diagonal,if_true]
  exact (h.continuousOn.inv₀ (fun _ hp => nondegenerate A hp a)).mul
    ((partial_smooth i H).cont.sub (partial_smooth i h).cont)

theorem relative_close (hz : 0 < z.1) :
    Close z (fun y => relative A y.1 y.2 i a) (fun y => lead A y.1 y.2 i a) := by
  have hc := rate_cont (low A).smooth_q (effective_smooth A) i a
  have hb := rates_bdd A i a hz
  refine ⟨hb.sub (Bdd.of_limit ((at_half hc z hz).tendsto.comp (at_point z))),?_⟩
  have hd := (diagonal_cont A hz a).tendsto.comp (at_point z)
  have h := ((diagonal_limit A hz a).div hd (nondegenerate A hz a)).sub_const 1
  rw [div_self (nondegenerate A hz a),sub_self] at h
  refine (hb.times_zero h).congr' ?_
  filter_upwards [positive hz] with y hy
  rw [relative,rate_formula i a (smooth_phi A y.1).regular (smooth_gamma A y.1).regular _ hy,
    rate_formula i a (low A).regular (effective_smooth A).regular _ hy]
  have hne := nondegenerate A hy a
  simp only [inverse,diagonal,if_true,lead,Function.comp_apply,Pi.div_apply]
  field_simp
  ring

theorem lead_cancellation (n : ℕ) (p : Point) (hp : 0 < p.1) :
    tracePair (lead A n p i) (lead A n p j) =
      partialD i (high A n).q p * partialD j (high A n).q p / 2 := by
  simp [tracePair,lead,Fin.sum_univ_four,rates,partial_sum A _ n p hp]
  ring

theorem source_cont (n : ℕ) : ContinuousOn (source A n i j) halfPlane := by
  have hs : ∀ v : Point → Four → ℝ, (∀ k, ContinuousOn (fun p => v p k) halfPlane) →
      ContinuousOn (fun p => ∑ k, v p k) halfPlane := by
    intro v hv
    simp only [Fin.sum_univ_four]
    exact (((hv 0).add (hv 1)).add (hv 2)).add (hv 3)
  have hi := fun k => relative_cont A i k n
  have hj := fun k => relative_cont A j k n
  have h := hs (fun p k => relative A n p i k * relative A n p j k)
    (fun k => (hi k).mul (hj k))
  exact (h.sub (((hs (fun p => relative A n p i) hi).mul
    (hs (fun p => relative A n p j) hj)).div_const 2)).div_const 4

theorem source_error (hz : 0 < z.1) :
    Tendsto (fun y : Sample => source A y.1 i j y.2 -
      partialD i (high A y.1).q y.2 * partialD j (high A y.1).q y.2 / 2)
      (near z) (𝓝 0) := by
  have h := Close.pair (u:=fun y => relative A y.1 y.2 i) (v:=fun y => lead A y.1 y.2 i)
    (U:=fun y => relative A y.1 y.2 j) (V:=fun y => lead A y.1 y.2 j)
    (fun a => relative_close A i a hz) (fun a => relative_close A j a hz)
  exact h.small.congr' ((positive hz).mono fun y hy => congrArg (source A y.1 i j y.2 - ·)
    (lead_cancellation A i j y.1 y.2 hy))

theorem backreaction :
    Weak (fun n => source A n i j) (einstein (low A).q (effective A) i j) := by
  let P : ℕ → Field := fun n p => partialD i (high A n).q p * partialD j (high A n).q p / 2
  have hp : Weak P (einstein (low A).q (effective A) i j) := by
    refine ((weak_high_product A i j).mul (g:=fun _ => 1/2)
      (fun _ _ => contDiffAt_const)).congr ?_ ?_
    · intro n p _
      simp only [P,Pi.mul_apply]
      ring
    intro p hz
    rw [einstein,trace_zero A p hz]
    simp only [Pi.mul_apply]
    ring
  have he : Weak (fun n => source A n i j - P n) 0 :=
    .strong (fun n => (source_cont A i j n).sub (hp.src n)) continuousOn_const
      (fun _ => source_error A i j)
  simpa only [sub_add_cancel,zero_add] using he.add hp

#print axioms relative_close
#print axioms lead_cancellation
#print axioms source_error
#print axioms backreaction

end ADM.Gowdy.Defect
