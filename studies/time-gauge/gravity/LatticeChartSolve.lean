import LatticeChartRates

/-! # A genuine simultaneous nonlinear solution from the joint estimates -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open LatticeCharge (Site Data charge synth idx)
variable {z : E → Q} {d : E → ℝ} {A B X Y : Mat E} {D M a : ℝ}

theorem Window.initial (w : Window z d B A M D) :
    Fixed (linked z d B) (system z d B 0) (M/400) := by
  refine ⟨⟨?_,?_,system_centered _ _ _ _⟩,system_moves Aligned.zero.eqv⟩
  · have h₁ := w.q.pair w.data
    have h₂ := w.factor.times (f := d) ((w.inv.mul (w.q.kin w.data w.data)).sub w.cov)
    have e : (system z d B 0).1 = fun s => scalarEq (z s) (d s) (B s) := by
      funext s
      simp only [system,Pi.zero_apply,add_zero]
    rw [e]
    refine (h₁.sub h₂).mono ?_
    have h := mul_le_mul_of_nonneg_right w.rad.initial w.rad.pos.le
    unfold originRate at h
    linarith only [h]
  · intro j
    have e : (system z d B 0).2 j = fun s => (-(1/2):ℝ) • center (flux (A s) (B s) j) :=
      funext fun s => vector_base (w.metric s) (w.mom s) j
    rw [e]
    have h : M^2 ≤ M := by nlinarith [w.rad.pos,w.rad.le]
    exact (w.control.project (w.data.mono h) j).mono
      (by linarith [mul_le_mul_of_nonneg_right w.rad.spatial w.rad.pos.le,w.rad.pos])

theorem Window.scalar (w : Window z d B A M D) (hx : Mcost X (2*M)) (ha : a ≤ 2*M)
    (hy : Mcost Y a) :
    Cost (system z d B (X+Y) - system z d B X - linear Y).1 (a/800) := by
  let q := fun s => (g (z s)).q
  let P := B+X
  have e : (system z d B (X+Y) - system z d B X - linear Y).1 =
      fun s => pair (A s) (Y s) - d s • ((g (z s)).w *
        (kin (q s) (P s) (Y s) + kin (q s) (Y s) (P s) + kin (q s) (Y s) (Y s))) :=
    funext fun s => scalar_step (w.metric s) _ _ _ _
  rw [e]
  have hu := w.data.add hx
  have hv := ((w.q.kin hu hy).add (w.q.kin hy hu)).add (w.q.kin (hy.mono ha) hy)
  refine ((w.control.cost.pair hy).sub (w.factor.times (f := d) (w.inv.mul hv))).mono ?_
  have h := mul_le_mul_of_nonneg_right w.rad.step hy.nonneg
  unfold variationRate at h
  linarith only [h]

theorem Window.variation (w : Window z d B A M D) (hx : Regular (linked z d B) X (2*M))
    (ha : a ≤ 2*M) (hy : Regular (linked z d B) Y a) :
    Fixed (linked z d B) (system z d B (X+Y) - system z d B X - linear Y) (a/800) := by
  refine ⟨⟨w.scalar hx.cost ha hy.cost,?_,source_centered _ _ _ _ _⟩,
    ((system_moves (hx.add hy).aligned.eqv).sub (system_moves hx.aligned.eqv)).sub
      hy.aligned.eqv.moves⟩
  intro j
  have e : (system z d B (X+Y) - system z d B X - linear Y).2 j =
      fun s => (-(1/2):ℝ) • center (flux (A s) (Y s) j) :=
    funext fun s => vector_step (w.metric s) _ _ (hy.aligned.comp s).sym j
  rw [e]
  exact (w.control.project hy.cost j).mono
    (by linarith only [mul_le_mul_of_nonneg_right w.rad.spatial hy.cost.nonneg])

theorem Window.solve (w : Window z d B A M D) :
    ∃ Z, Regular (linked z d B) Z (2*M) ∧ system z d B Z = 0 :=
  nonlinear geometry _ M w.rad.pos w.initial fun hx _ ha hy => w.variation hx ha hy

#print axioms Window.solve
end ADM.Quantum.LatticeChart
