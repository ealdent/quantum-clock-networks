import ClockFlow.ContinuousGap

/-! A single theorem for arbitrary spacing, initial mass, and every
finite resolution of the same continuous interval. -/
noncomputable section
namespace ClockFlow.Interval
open Real Distance
variable {s a b : ℝ}

def finish (s a : ℝ) := (1-a)/(1+a*sinh s^2)

theorem best (hs : 0 < s) (ha : a ∈ Set.Ioo (0:ℝ) 1) : Model s a (finish s a) := by
  have f := ha.1
  have r := sub_pos.mpr ha.2
  refine ⟨hs,f,div_pos r (by positivity),?_⟩
  rw [shortfall,finish,cosh_sq]
  field_simp
  ring

theorem optimum (L : Reading a b) (hs : 0 < s) (h : L.Gap s) :
    b ≤ finish s a := by
  have q := L.distance_price hs h
  have a0 := L.left
  rw [cosh_sq] at q
  apply (le_div_iff₀ (by positivity : 0 < 1+a*sinh s^2)).mpr
  linarith

theorem one_interval (hs : 0 < s) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    ∃ L : Reading a (finish s a), L.Gap s ∧
      (∀ K : Reading a (finish s a), K.Gap s ↔ K.ν = L.ν) ∧
      ∀ u > s, ¬ L.Gap u := by
  let p := best hs ha
  refine ⟨p.law,p.sharp_gap,p.sharp_iff,?_⟩
  intro u hu h
  have k := p.law.distance_price (hs.trans hu) h
  have e := p.sat
  unfold shortfall at e
  have cs : cosh s < cosh u := by
    rw [cosh_lt_cosh,abs_of_pos hs,abs_of_pos (hs.trans hu)]
    exact hu
  have f := mul_lt_mul_of_pos_left (show cosh s^2 < cosh u^2 by
    nlinarith [cosh_pos s]) (mul_pos ha.1 p.right)
  linarith

theorem match_finite (p : Model s a b) (k l : ℕ) (m : ℕ) (e : k+l=m) (hm : 0 < m) :
    let t := cosh (s/m)
    Interval.cumulative s a (k/m) =
      Distance.cumulative (wave m t) (wave k t) (wave l t) a := by
  dsimp only
  have z : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have q : (k:ℝ) + l = m := by exact_mod_cast e
  rw [p.curve,on_axis,on_axis,on_axis,mul_div_cancel₀ _ z]
  rw [show s*(k/m) = k*(s/m) by ring,show s*(1-k/m) = l*(s/m) by
    field_simp
    linear_combination -s*q]

end ClockFlow.Interval
