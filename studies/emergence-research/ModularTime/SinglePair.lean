import ModularTime.CountableChoice

namespace ModularTime.Choice
open Set Real Returns Ruler
open scoped ComplexConjugate
noncomputable section
variable {I : Type*} {E p : I → ℝ} {Q : I → I → ℂ} {i j k l : I}

def shift (E : I → ℝ) (Q : I → I → ℂ) (t : ℝ) (i j : I) :=
  phase ((E i-E j)*t)*Q i j

def rename (p : I → ℝ) (Q : I → I → ℂ) (i j : I) :=
  phase (p i-p j)*Q i j

def selectable (E : I → ℝ) (Q : I → I → ℂ) :=
  ∃ B : ℕ → I → I → ℂ, ∀ p : I → ℝ, ∃ n t, shift E (B n) t = rename p Q

theorem live {z : ℂ} {w : ℝ} (nz : z ≠ 0) (nw : w ≠ 0) :
    Dial (fun t => phase (w*t)*z) where
  cont := by unfold phase; fun_prop
  move t s r := by
    simp only [dist_eq_norm_sub,mul_add,phase_add]
    rw [show phase (w*t)*phase (w*r)*z - phase (w*s)*phase (w*r)*z =
      (phase (w*t)*z - phase (w*s)*z)*phase (w*r) by ring,norm_mul,modulus,mul_one]
  live := by
    refine ⟨π/w,?_⟩
    rw [mul_div_cancel₀ _ nw,mul_zero,show phase π = -1 from Complex.exp_pi_mul_I]
    intro e
    have k := mul_right_cancel₀ nz e
    norm_num [phase] at k

theorem separate (m : k ≠ l)
    (a : ¬(i = k ∧ j = l)) (b : ¬(i = l ∧ j = k)) (s : ℝ) :
    ∃ p : I → ℝ, p i-p j = 0 ∧ p k-p l = s := by
  classical
  by_cases r : i = k ∨ j = k
  · have g : i ≠ l := by grind
    have w : j ≠ l := by grind
    exact ⟨fun x => if x = l then -s else 0,by simp [g,w,m]⟩
  push Not at r
  exact ⟨fun x => if x = k then s else 0,by simp [r.1,r.2,m.symm]⟩

/-- A single changing entry excludes every other unordered
off-diagonal pair, even a pair of equal energies. -/
theorem pair_only (s : selectable E Q) (g : E i ≠ E j) (e : Q i j ≠ 0)
    (m : k ≠ l) (v : Q k l ≠ 0) : (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  by_contra! n
  obtain ⟨B,h⟩ := s
  let A := fun n t => shift E (B n) t i j
  let C := fun n t => shift E (B n) t k l
  have d (n t) (m : A n t = Q i j) : Dial (A n) := by
    apply live _ (sub_ne_zero.mpr g)
    intro u
    exact e (by rw [← m];simp [A,shift,u])
  obtain ⟨a,r⟩ := escape (Q k l) v A C (Q i j) d
  obtain ⟨p,p₀,p₁⟩ := separate (i := i) (j := j) m
    (fun h => n.1 h.1 h.2) (fun h => n.2 h.1 h.2) a
  obtain ⟨o,t,u⟩ := h p
  apply r o t
  · simp [A,u,rename,p₀,phase]
  simp [C,u,rename,p₁]
end
end ModularTime.Choice
