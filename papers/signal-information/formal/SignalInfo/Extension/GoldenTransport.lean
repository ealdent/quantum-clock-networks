import SignalInfo.Extension.GoldenReturn

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology
open SignalInfo Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {E : Type} [Fintype E] [DecidableEq E]

open SignalInfo.BlockDomination SignalLab
variable {n : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {K G : RMat (Fin n)} {R : Ensemble n E} {U : Blocks (Fin n) E}
  {q : Fin n → E → ℝ}

variable {M : RMat (Fin n)} {i j l : Fin n} {V W : CMat E}

/-- Equality of all the diagonal blocks after a scalar shift. -/
def Saturates (M : RMat (Fin n)) (U : Blocks (Fin n) E) (q : Fin n → E → ℝ) :=
  ∀ i, exp ℝ (coupled M U) i i * D (q i) = exp ℝ M i i • D (q i)

variable [Nonempty E]

/-- Both return products restrict to identities. This also applies to a
single active edge between possibly different support spaces. -/
theorem Route.returns (m : ∀ i j, 0 ≤ M i j) (k : M.IsHermitian)
    (u : EdgeData M U q) (d : Saturates M U q) (w : Route M U i j V) :
    V * Vᴴ * D (q i) = D (q i) ∧ Vᴴ * V * D (q j) = D (q j) ∧
    V * Vᴴ * liveProj (q i) = liveProj (q i) ∧
    Vᴴ * V * liveProj (q j) = liveProj (q j) := by
  have a := (w.join (w.back k u)).closed m u (d i)
  have b := ((w.back k u).join w).closed m u (d j)
  exact ⟨a.1,b.1,a.2,b.2⟩

theorem Route.transported (m : ∀ i j, 0 ≤ M i j) (k : M.IsHermitian)
    (u : EdgeData M U q) (d : Saturates M U q) (w : Route M U i j V) :
    Vᴴ * D (q i) * V = D (q j) := by
  rw [Matrix.mul_assoc,← w.move u,← Matrix.mul_assoc]
  exact (w.returns m k u d).2.1

/-- A positive walk gives the same transport on the support as every
term contributing to the corresponding matrix power. -/
theorem Route.power (m : ∀ i j, 0 ≤ M i j) (k : M.IsHermitian)
    (u : EdgeData M U q) (d : Saturates M U q) (w : Route M U i j V) (r : ℕ) :
    (coupled M U ^ r) i j * D (q j) = (M^r) i j • (V * D (q j)) := by
  induction r generalizing i V with
  | zero =>
    by_cases e : i = j
    · subst j
      simp [(w.closed m u (d i)).1]
    simp [e]
  | succ r ih =>
    rw [pow_succ',pow_succ',Matrix.mul_apply,Matrix.mul_apply,Matrix.sum_mul,Finset.sum_smul]
    refine sum_congr rfl fun l _ => ?_
    by_cases h : M i l = 0
    · simp [coupled,h]
    have a : Route M U i l (U i l) := Route.single ((m i l).lt_of_ne (Ne.symm h))
    have b := ih ((a.back k u).join w)
    have t : U i l * (U i l)ᴴ * (V * D (q j)) = V * D (q j) := by
      rw [w.move u,← Matrix.mul_assoc,(a.returns m k u d).1]
    rw [Matrix.mul_assoc,b,Matrix.mul_smul,coupled,of_apply,Matrix.smul_mul,
      Matrix.mul_assoc _ V,← Matrix.mul_assoc (U i l),t,smul_smul,mul_comm]

theorem Route.heat (m : ∀ i j, 0 ≤ M i j) (k : M.IsHermitian)
    (u : EdgeData M U q) (d : Saturates M U q) (w : Route M U i j V) :
    exp ℝ (coupled M U) i j * D (q j) = exp ℝ M i j • (V * D (q j)) := by
  have a := (exp_entry (coupled M U) i j).mul_right (D (q j))
  have b := (exp_entry M i j).smul_const (V * D (q j))
  simp only [Matrix.smul_mul,w.power m k u d,smul_smul] at a
  simp only [smul_eq_mul] at b
  exact a.unique b

end SignalRead.Extension
