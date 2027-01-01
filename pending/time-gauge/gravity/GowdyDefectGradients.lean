import GowdyDefectStress

/-! # Quadratic defect in the actual symmetry-reduced metric field -/
noncomputable section
namespace ADM.Gowdy.Defect
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 215000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 1250000
set_option maxRecDepth 2300


variable {φ : Field} (A : ℝ) (i j : Four)

theorem partial_smooth (hf : Smooth2 φ) : Smooth1 (partialD i φ) := by
  fin_cases i
  · exact hf.first_t
  · exact hf.first_x
  · exact fun _ _ => contDiffAt_const
  exact fun _ _ => contDiffAt_const

theorem weak_high_dx : Weak (fun n => dx (high A n).q) 0 := by
  have h := Weak.derivative (g:=0) (f:=fun n => (high A n).q)
    (fun n => first (high A n).smooth_q) (fun _ _ => contDiffAt_const) (fun _ => q_zero A)
  exact h.congr (fun _ _ _ => rfl) fun p _ => (hasDerivAt_const p.2 (0:ℝ)).deriv

theorem weak_high_dt : Weak (fun n => dt (high A n).q) 0 := by
  have h : Weak (fun n => outgoing (high A n).q) 0 :=
    .strong (fun n => (high A n).smooth_q.first_t.cont.add (high A n).smooth_q.first_x.cont)
      continuousOn_const (fun _ => outgoing_zero A)
  exact (h.sub (weak_high_dx A)).congr (fun _ _ _ => add_sub_cancel_right _ _) (by simp [EqOn])

theorem weak_high_partial : Weak (fun n => partialD i (high A n).q) 0 := by
  fin_cases i
  · exact weak_high_dt A
  · exact weak_high_dx A
  · exact Weak.fixed continuousOn_const
  exact Weak.fixed continuousOn_const

theorem partial_sum (n : ℕ) (p : Point) (hp : 0 < p.1) :
    partialD i (phi A n) p = partialD i (low A).q p + partialD i (high A n).q p := by
  fin_cases i
  · exact (low A).dt_sum (high A n) p hp
  · exact (low A).dx_sum (high A n) p hp
  · exact (add_zero _).symm
  exact (add_zero _).symm

theorem weak_partial : Weak (fun n => partialD i (phi A n)) (partialD i (low A).q) :=
  ((Weak.fixed (partial_smooth i (low A).smooth_q).cont).add
    (weak_high_partial A i)).congr (fun n p hp => (partial_sum A i n p hp).symm)
    (by simp [EqOn])

def temporal : Four → ℝ := ![1,0,0,0]

theorem split (f : Field) (p : Point) :
    partialD i f p = temporal i * outgoing f p - beam i * dx f p := by
  fin_cases i <;> simp [partialD,temporal,beam,outgoing]

def factor (i j : Four) (f : Field) (p : Point) :=
  temporal i * temporal j * outgoing f p +
    (beam i*beam j-temporal i*beam j-beam i*temporal j) * dx f p

theorem decompose (f : Field) (p : Point) (hp : 0 < p.1) :
    partialD i f p * partialD j f p =
    factor i j f p * outgoing f p - (beam i*beam j/p.1)*flux f p := by
  rw [split i,split j]
  simp only [outgoing,factor,flux,Pi.add_apply]
  field_simp
  ring

theorem weak_remainder : Weak (fun n => factor i j (high A n).q * outgoing (high A n).q) 0 := by
  refine .strong (fun n => ?_) continuousOn_const ?_
  · have hx := (high A n).smooth_q.first_x.cont
    have ho := (high A n).smooth_q.first_t.cont.add hx
    exact ((continuousOn_const.mul ho).add (continuousOn_const.mul hx)).mul ho
  intro p hp
  have hd := outgoing_zero A hp
  have b (c : ℝ) : Bdd p (fun _ => c) := Bdd.of_limit tendsto_const_nhds
  have hb : Bdd p (fun y => dx (high A y.1).q y.2) :=
    (high_bounds A hp).2.2.1.congr (Eventually.of_forall fun y =>
      ((high A y.1).dx_q y.2.1 y.2.2).symm)
  exact (((b (temporal i*temporal j)).mul (Bdd.of_limit hd)).add
    ((b (beam i*beam j-temporal i*beam j-beam i*temporal j)).mul hb)).times_zero hd

theorem weak_high_product :
    Weak (fun n => partialD i (high A n).q * partialD j (high A n).q)
      (fun p => 2 * Ric (low A).q (effective A) i j p) := by
  have h : Smooth1 (fun p => beam i*beam j / p.1) := fun _ hp =>
    contDiffAt_const.div contDiffAt_fst hp.ne'
  refine ((weak_remainder A i j).sub ((weak_high_flux A).mul h)).congr
    (fun n p hp => (decompose i j (high A n).q p hp).symm) ?_
  intro p hp
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.zero_apply,effective_ricci A p hp]
  ring

theorem gradient_defect :
    Weak (fun n => partialD i (phi A n) * partialD j (phi A n) -
          partialD i (low A).q * partialD j (low A).q)
      (fun p => 2 * Ric (low A).q (effective A) i j p) := by
  have hc := (weak_high_partial A j).mul (partial_smooth i (low A).smooth_q)
  have hd := (weak_high_partial A i).mul (partial_smooth j (low A).smooth_q)
  refine (((weak_high_product A i j).add hc).add hd).congr ?_ (by simp [EqOn])
  intro n p hp
  simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,partial_sum A _ n p hp]
  ring

theorem einstein_defect :
    Weak (fun n p => (partialD i (phi A n) p * partialD j (phi A n) p -
      partialD i (low A).q p * partialD j (low A).q p) / 2)
      (einstein (low A).q (effective A) i j) := by
  refine ((gradient_defect A i j).mul (g:=fun _ => 1/2) (fun _ _ => contDiffAt_const)).congr ?_ ?_
  · intro n p _
    simp only [Pi.mul_apply,Pi.sub_apply]
    ring
  intro p hp
  rw [einstein,trace_zero A p hp]
  simp only [Pi.mul_apply]
  ring

#print axioms weak_partial
#print axioms weak_high_product
#print axioms gradient_defect
#print axioms einstein_defect

end ADM.Gowdy.Defect
