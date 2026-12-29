import SignalInfo.Extension.Contact

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

def Adjacent (i j : Fin n) := i.val + 1 = j.val ∨ j.val + 1 = i.val

theorem activeFloor {K : RMat (Fin n)} (off : Off K) (e : exp ℝ K = G)
    (tight : ∀ i j, i ≠ j → K i j * (G i j - Real.sqrt (p i*p j)*c i j) = 0)
    {i j : Fin n} (ne : i ≠ j) (z : c i j = 0) : K i j = 0 := by
  by_contra a
  have l := (activeComponent off e i j).mpr (.single ⟨ne,lt_of_le_of_ne (off i j ne) (Ne.symm a)⟩)
  have t := (mul_eq_zero.mp (tight i j ne)).resolve_left a
  simp [z,l] at t

theorem pathCut {K : RMat (Fin n)} (band : ∀ i j, i ≠ j → ¬ Adjacent i j → K i j = 0)
    {i j : Fin n} (s : i.val + 1 = j.val) (a : Active K i j) : 0 < K i j := by
  by_contra h
  have step (k : Fin n) (t : Active K i k) : k.val ≤ i.val := by
    induction t with
    | refl => exact le_rfl
    | @tail l m _ f ih =>
      have u : Adjacent l m := by
        by_contra b
        exact f.2.ne' (band l m f.1 b)
      unfold Adjacent at u
      by_contra g
      have r : l = i := Fin.ext (by omega)
      have v : m = j := Fin.ext (by omega)
      subst l; subst m; exact h f.2
  have := step j a
  omega

variable [NeZero n]

/-- Proposition 2(c), with arbitrary positive priors. -/
theorem pathOptimum (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (sym : ∀ i j, c i j = c j i) (lt : ∀ i j, i ≠ j → c i j < 1)
    (onPath : ∀ i j, Adjacent i j → 0 < c i j)
    (zero : ∀ i j, i ≠ j → ¬ Adjacent i j → c i j = 0)
    (g : G ∈ Feasible p c) (best : ∀ A ∈ Feasible p c, seriesEntropy A ≤ seriesEntropy G) :
    let K := matLog g.1.isHermitian
    (∀ i j, i ≠ j → ¬ Adjacent i j → K i j = 0) ∧
    (∀ i j, Adjacent i j → 0 < K i j ∧ G i j = Real.sqrt (p i*p j)*c i j) ∧
    ∀ H : RMat (Fin n), ∀ h : H.PosDef, (∀ i, H i i = p i) →
      (∀ i j, Adjacent i j → H i j = Real.sqrt (p i*p j)*c i j) →
      (∀ i j, i ≠ j → ¬ Adjacent i j → matLog h.isHermitian i j = 0) → H = G := by
  intro K
  obtain ⟨pd,off,tight,_⟩ := maximizer_kkt hp sp sym lt g best
  have e := exp_matLog _ pd
  have band : ∀ i j, i ≠ j → ¬ Adjacent i j → K i j = 0 :=
    fun i j l b => activeFloor off e tight l (zero i j l b)
  have up (i j : Fin n) (s : i.val+1 = j.val) : 0 < K i j := by
    have z := lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr (mul_pos (hp i) (hp j)))
      (onPath i j (.inl s))) (g.2.2 i j (by omega))
    exact pathCut band s ((activeComponent off e i j).mp z.ne')
  have bind (i j : Fin n) (l : Adjacent i j) :
      0 < K i j ∧ G i j = Real.sqrt (p i*p j)*c i j := by
    have x : 0 < K i j := by
      rcases l with t|t
      · exact up i j t
      have u : K j i = K i j := by simpa using (matLog_isHermitian g.1.isHermitian).apply i j
      rw [← u]; exact up j i t
    exact ⟨x,sub_eq_zero.mp ((mul_eq_zero.mp (tight i j (by unfold Adjacent at l; omega))).resolve_left x.ne')⟩
  refine ⟨band,bind,?_⟩
  intro H h d b t
  have f (i j : Fin n) (a : H i j ≠ G i j) : j ≠ i ∧ ¬ Adjacent j i := by
    constructor
    · rintro rfl; exact a ((d _).trans (g.2.1 _).symm)
    intro l
    have r : Adjacent i j := l.symm
    exact a ((b i j r).trans (bind i j r).2.symm)
  exact sparseLogUnique h (g.1.isHermitian.posDef_iff_eigenvalues_pos.mpr pd)
    (by simp [Matrix.trace,d,sp]) (tr_one sp g)
    (fun i j a => t j i (f i j a).1 (f i j a).2)
    (fun i j a => band j i (f i j a).1 (f i j a).2)

end SignalRead.Extension
