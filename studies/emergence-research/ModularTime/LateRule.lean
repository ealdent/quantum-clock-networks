import ModularTime.LateDuel
import ModularTime.LagPayoff

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology


open SpectrumTest
variable {a c : ℝ} {D : Challenge a} {μ : Measure ℝ} [IsFiniteMeasure μ]

structure Lower (D : Challenge a) (c : ℝ) : Prop where
  nontrivial : c < 1
  bound : ∀ x ∈ Icc (0:ℝ) 1, D.sum*c ≤ D.value x
  strict : ∀ x ∈ Ico (0:ℝ) (1/2), D.sum*c < D.value x

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {A : Device H}

def InBand (μ : Measure ℝ) : Prop := ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1

omit [IsFiniteMeasure μ] in
theorem change (h : A.Spectral μ) (t : ℝ) : A.diff t = payoff μ t := by
  rw [A.difference,h.re,even,payoff,h.data.mass,echo]
  ring

theorem Lower.counter (e : Lower D c) (b : InBand μ) (h : A.Spectral μ) :
    ∃ j, a ≤ D.delay j ∧ A.diff (D.delay j) ≤ 2*(A.p*(1-A.p))*(1-c) := by
  obtain ⟨j,hj⟩ := D.hit (b.mono e.bound)
  refine ⟨j,D.atLeast j,?_⟩
  rw [change h,payoff,← h.data.mass]
  linarith

theorem Lower.limit (e : Lower D c) (b : InBand μ) (h : A.Spectral μ) :
    ∃ t, a ≤ t ∧ A.diff t ≤ (1-c)/2 := by
  obtain ⟨j,t,d⟩ := e.counter b h
  refine ⟨_,t,d.trans ?_⟩
  nlinarith [mul_nonneg (sq_nonneg (A.p-1/2)) (sub_nonneg.mpr e.nontrivial.le)]

theorem Lower.equal (e : Lower D c) (b : InBand μ) (h : A.Spectral μ)
    (best : ∀ t, a ≤ t → (1-c)/2 ≤ A.diff t) :
    A.p = 1/2 ∧ (∀ j, A.diff (D.delay j) = (1-c)/2) ∧
        ∀ᵐ x ∂μ, x ∈ Icc (1/2:ℝ) 1 := by
  obtain ⟨j,t,d⟩ := e.counter b h
  have p : A.p = 1/2 := by
    by_contra ne
    have w := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) (sub_pos.mpr e.nontrivial)
    nlinarith [best _ t]
  have m : μ.real univ = 1/4 := by rw [h.data.mass,p]; norm_num
  have v (i : ℕ) : echo μ (D.delay i) ≤ μ.real univ * c := by
    have v := best _ (D.atLeast i)
    rw [change h,payoff,m] at v
    rw [m]
    linarith
  obtain ⟨u,z⟩ := D.tight (b.mono e.bound) v
  refine ⟨p,fun i => ?_,?_⟩
  · rw [change h,payoff,u,m]
    ring
  filter_upwards [b,z] with x k l
  exact ⟨le_of_not_gt fun g => (e.strict x ⟨k.1,g⟩).ne l.symm,k.2⟩

theorem minimax (e : Lower D c) (b : InBand μ) (h : A.Spectral μ)
    (mass : μ.real univ = 1/4) (envelope : ∀ t, a ≤ t → echo μ t ≤ c/4) :
    IsLeast (A.diff '' Ici a) ((1-c)/2) := by
  have lo (t : ℝ) (z : a ≤ t) : (1-c)/2 ≤ A.diff t := by
    rw [change h,payoff,mass]
    linarith [envelope _ z]
  exact ⟨⟨D.delay 0,D.atLeast 0,(e.equal b h lo).2.1 0⟩,by
    rintro _ ⟨t,q,rfl⟩
    exact lo _ q⟩

end ModularTime.Alarm

