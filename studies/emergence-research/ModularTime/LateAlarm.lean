import ModularTime.LateUnique

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology


open SpectrumTest

def Allowed (μ : Measure ℝ) := IsFiniteMeasure μ ∧ InBand μ ∧ μ.real univ ≤ 1/4

variable {a : ℝ} {μ : Measure ℝ} {u z w : SeqR}

theorem Balanced.unique (h : Balanced a u z) (p : Small a) (b : Allowed μ)
    (win : ∀ t, a ≤ t → guaranteed a u ≤ payoff μ t) : μ = trial a u := by
  obtain ⟨inst,e,f⟩ := b
  haveI := trial_finite a h.radius.sum
  obtain ⟨w,y⟩ := p.weights (z := z) h.close
  let D := y.challenge p h.close
  have ne := h.lower p y h.close
  have lo : ∀ᵐ x ∂μ, D.sum * level a u ≤ D.value x := e.mono ne.bound
  have m (j : ℕ) := win _ (D.atLeast j)
  unfold guaranteed payoff at m
  have v : μ.real univ = 1/4 := by
    obtain ⟨j,t⟩ := D.hit lo
    by_contra neq
    have s := mul_pos (sub_pos.mpr (lt_of_le_of_ne f neq)) (sub_pos.mpr ne.nontrivial)
    linarith [m j]
  have top (j : ℕ) : echo μ (D.delay j) ≤ μ.real univ * level a u := by
    rw [v]
    have jv := m j
    rw [v] at jv
    linarith
  obtain ⟨eq,g⟩ := D.tight lo top
  have b : InHalf μ := by
    filter_upwards [e,g] with x ex gx
    exact ⟨le_of_not_gt fun l => (ne.strict x ⟨ex.1,l⟩).ne gx.symm,ex.2⟩
  refine Narrow.complete (z := z) h.close b (trial_support a u)
    (v.trans (trial_mass p h.radius).symm) ?_
  intro i
  have f := h.onPeak p y h.close (i+1)
  change echo μ (D.delay (i+1)) = echo (trial a u) ((y.challenge p h.close).delay (i+1))
  rw [eq,f,v]
  ring

theorem Balanced.value (h : Balanced a u z) (p : Small a) :
    IsGreatest {r : ℝ | ∃ ν, Allowed ν ∧ ∀ t, a ≤ t → r ≤ payoff ν t} (guaranteed a u) := by
  obtain ⟨i,b,m⟩ := trial_feasible p h.radius
  refine ⟨⟨_,⟨i,b,m.le⟩,fun _ v => h.wins p v⟩,?_⟩
  rintro r ⟨ν,ad,v⟩
  obtain ⟨w,y⟩ := p.weights (z := z) h.close
  have g := h.lower p y h.close
  let D := y.challenge p h.close
  obtain ⟨inst,e,f⟩ := ad
  obtain ⟨j,t⟩ := D.hit (e.mono g.bound)
  have k := v _ (D.atLeast j)
  unfold guaranteed
  unfold payoff at k
  linarith [mul_nonneg (sub_nonneg.mpr f) (sub_nonneg.mpr g.nontrivial.le)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {A : Device H}

/-- For any stationary binary device whose centered spectrum lies in the unit
band, equality identifies the first-answer probability and the entire
centered spectral measure, including mass on sets of Lebesgue measure zero. -/
theorem Balanced.clock (h : Balanced a u z) (p : Small a)
    [IsFiniteMeasure μ] (b : InBand μ) (g : A.Spectral μ) :
    (∃ t, a ≤ t ∧ A.diff t ≤ guaranteed a u) ∧
    ((∀ t, a ≤ t → guaranteed a u ≤ A.diff t) ↔ A.p = 1/2 ∧ μ = trial a u) := by
  obtain ⟨w,y⟩ := p.weights (z := z) h.close
  have lo := h.lower p y h.close
  refine ⟨lo.limit b g,fun v => ?_,?_⟩
  · have m : μ.real univ ≤ 1/4 := by rw [g.data.mass]; nlinarith [sq_nonneg (A.p-1/2)]
    exact ⟨(lo.equal b g v).1,h.unique p ⟨inferInstance,b,m⟩
      (fun t s => (v t s).trans_eq (change g t))⟩
  rintro ⟨_,rfl⟩ t s
  rw [change g]
  exact h.wins p s

/-- No input spectrum or time adversary is assumed. The construction, optimality
and uniqueness all hold on the explicit short-delay interval. -/
theorem full (a : ℝ) (ha : 0 < a) (hs : a ≤ 1/4) :
    ∃ u : SeqR, Ball u (1/32) ∧
      IsGreatest {r : ℝ | ∃ ν, Allowed ν ∧ ∀ t, a ≤ t → r ≤ payoff ν t} (guaranteed a u) ∧
      Allowed (trial a u) ∧
      ∀ μ, Allowed μ → ((∀ t, a ≤ t → guaranteed a u ≤ payoff μ t) ↔ μ = trial a u) := by
  have p : Small a := ⟨ha,hs⟩
  obtain ⟨u,z,h⟩ := p.balance
  obtain ⟨i,b,m⟩ := trial_feasible p h.radius
  refine ⟨u,h.radius,h.value p,⟨i,b,m.le⟩,fun _ e => ⟨h.unique p e,?_⟩⟩
  rintro rfl t v
  exact h.wins p v

end ModularTime.Alarm

