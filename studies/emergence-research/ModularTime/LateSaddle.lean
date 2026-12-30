import ModularTime.LateLaw

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology


def prepend (r : ℝ) (v : SeqR) : SeqR
  | 0 => r
  | n+1 => v n

variable {a : ℝ} {u z w : SeqR}

def Weights.challenge (h : Weights a z w) (p : Small a) (s : Narrow z) : Challenge a where
  delay := prepend a (shifted z)
  atLeast
    | 0 => le_rfl
    | j+1 => p.u.trans (s.tail j)
  w := prepend 1 w
  pos
    | 0 => zero_lt_one
    | j+1 => h.positive j
  total := (summable_nat_add_iff 1).mp h.bound.sum

theorem Weights.value (h : Weights a z w) (p : Small a) (s : Narrow z) (x : ℝ) :
    (h.challenge p s).value x = test a z w x := by
  let D := h.challenge p s
  change wave D.w D.delay x = _
  rw [wave,(wavesum D.total D.delay x).tsum_eq_zero_add]
  change 1*tone a x + wave w (shifted z) x = _
  rw [one_mul,test]

theorem Balanced.onPeak (h : Balanced a u z) (p : Small a)
    (y : Weights a z w) (s : Narrow z) (j : ℕ) :
    echo (trial a u) ((y.challenge p s).delay j) = level a u/4 := by
  rw [trial_echo p h.radius,level]
  have e : play a u ((y.challenge p s).delay j) = ratio a u := by
    cases j with
    | zero => exact p.hits
    | succ j => exact h.peaks j
  have v : 0 < ratio a u+1 := by linarith [p.ratio_min h.radius]
  rw [e]
  field_simp

theorem Balanced.pay (h : Balanced a u z) (p : Small a)
    (y : Weights a z w) (s : Narrow z) :
    mean (test a z w) = (y.challenge p s).sum * level a u := by
  haveI := trial_finite a h.radius.sum
  let D := y.challenge p s
  have v := (D.avg (trial a u)).tsum_eq
  have c : ∀ᵐ x ∂trial a u, D.value x = mean (test a z w) :=
    (trial_support a u).mono (fun x hx => (y.value p s x).trans (y.same x hx))
  have b (j : ℕ) : echo (trial a u) (D.delay j) = level a u/4 := h.onPeak p y s j
  simp_rw [b] at v
  rw [D.total.tsum_mul_right,integral_congr_ae c, integral_const,smul_eq_mul,
    trial_mass p h.radius] at v
  change mean (test a z w) = D.sum * level a u
  unfold Challenge.sum
  linarith

theorem Balanced.lower (h : Balanced a u z) (p : Small a)
    (y : Weights a z w) (s : Narrow z) : Lower (y.challenge p s) (level a u) where
  nontrivial := by
    rw [level,div_lt_one (by linarith [p.ratio_min h.radius])]
    linarith
  bound x hx := by
    rw [y.value,← h.pay p y s]
    rcases lt_or_ge x (1/2) with k|k
    · exact (y.off p s ⟨hx.1,k⟩).le
    exact (y.same _ ⟨k,hx.2⟩).symm.le
  strict x hx := by
    rw [y.value,← h.pay p y s]
    exact y.off p s hx

def Feasible (μ : Measure ℝ) := IsFiniteMeasure μ ∧ InBand μ ∧ μ.real univ = 1/4

theorem trial_feasible (p : Small a) (h : Ball u (1/32)) : Feasible (trial a u) :=
  ⟨trial_finite a h.sum,(trial_support a u).band,trial_mass p h⟩

theorem Balanced.wins (h : Balanced a u z) (p : Small a) {t : ℝ} (g : a ≤ t) :
    guaranteed a u ≤ payoff (trial a u) t := by
  rw [guaranteed,payoff,trial_mass p h.radius]
  linarith [h.envelope p t g]

theorem Balanced.blocks (h : Balanced a u z) (p : Small a)
    {μ : Measure ℝ} (b : Feasible μ) :
    ∃ t, a ≤ t ∧ payoff μ t ≤ guaranteed a u := by
  obtain ⟨inst,e,f⟩ := b
  obtain ⟨w,y⟩ := p.weights (z := z) h.close
  let D := y.challenge p h.close
  obtain ⟨j,t⟩ := D.hit (e.mono (h.lower p y h.close).bound)
  refine ⟨D.delay j,D.atLeast j,?_⟩
  rw [payoff,guaranteed]
  rw [f] at t ⊢
  linarith

end ModularTime.Alarm

