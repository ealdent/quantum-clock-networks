import SignalInfo.Extension.Symmetry

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

def response (A : RMat (Fin n)) (Dg t : ℝ) :=
  (thermal (t • A) * A).trace / Dg

variable [NeZero n] {A : RMat (Fin n)} {Dg : ℝ}

theorem TransitiveGraph.hasEdge (g : TransitiveGraph A Dg) :
    ∃ i j, A i j = 1 := by
  by_contra! h
  have t := g.degree 0
  simp [fun j => (g.simple 0 j).resolve_right (h _ _)] at t
  exact g.pos.ne t

theorem TransitiveGraph.edge (g : TransitiveGraph A Dg) (t : ℝ) (i j : Fin n) (e : A i j = 1) :
    thermal (t • A) i j = response A Dg t/n := by
  let M := thermal (t • A)
  have k (a b) (v : A a b = 1) : M a b = M i j := by
    obtain ⟨f,m,q⟩ := g.edges i j a b e v
    have h := heatPerm f m t i j
    rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    exact (show M (f j) (f i) = M (f i) (f j) by
      simpa [M] using (thermalPD (g.herm t)).isHermitian.apply (f i) (f j)).trans h
  have r (a b) : M a b * A b a = M i j * A a b := by
    rw [show A b a = A a b by simpa using g.sym.apply a b]
    rcases g.simple a b with z|z
    · simp [z]
    rw [k a b z]
  have q : (M*A).trace = (n:ℝ)*(M i j * Dg) := by
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,r,← Finset.mul_sum,g.degree,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  change M i j = (M*A).trace / Dg / n
  rw [q,← mul_assoc,mul_div_cancel_right₀ _ g.pos.ne',mul_div_cancel_left₀ _ cardPos.ne']

theorem TransitiveGraph.derivative (g : TransitiveGraph A Dg) (t : ℝ) :
    response A Dg t = deriv (fun u : ℝ => logZr (u • A)) t / Dg := by
  rw [(logZderiv g.sym t).deriv]; rfl

omit [NeZero n] in
theorem TransitiveGraph.atZero (g : TransitiveGraph A Dg) :
    response A Dg 0 = 0 := by
  simp [response,thermal,Matrix.trace,g.diag]

theorem TransitiveGraph.bound (g : TransitiveGraph A Dg) (t : ℝ) :
    response A Dg t ≤ 1 := by
  obtain ⟨i,j,e⟩ := g.hasEdge
  have r := (le_abs_self _).trans
    (entry_bound uniformPos (thermalPD (g.herm t)).posSemidef (g.vertex t) i j)
  rw [g.edge t i j e,uniform,uniform,Real.sqrt_mul_self (by positivity)] at r
  exact (div_le_div_iff_of_pos_right cardPos).mp r

theorem scaledValue (g : TransitiveGraph A Dg) (t : ℝ) :
    seriesEntropy (thermal (t • A)) + t * (response A Dg t * Dg) = logZr (t • A) := by
  have h := thermalValue (g.herm t)
  rwa [response,div_mul_cancel₀ _ g.pos.ne',← smul_eq_mul,← trace_smul,← Matrix.mul_smul]

theorem TransitiveGraph.increasing (g : TransitiveGraph A Dg) :
    StrictMono (response A Dg) := by
  intro s t l
  have ne : thermal (s • A) ≠ thermal (t • A) := by
    intro z
    obtain ⟨i,j,e⟩ := g.hasEdge
    have k : i ≠ j := by intro a; subst j; simp [g.diag] at e
    have r := realExpInj (centeredHerm (g.herm s)) (centeredHerm (g.herm t))
      ((thermalExp (g.herm s)).trans (z.trans (thermalExp (g.herm t)).symm))
    exact l.ne (by simpa [centered,k,e] using congrFun (congrFun r i) j)
  have u := strictThermal (g.herm t) (thermalPD (g.herm s)).posSemidef (thermalMass (g.herm s)) ne
  have v := strictThermal (g.herm s) (thermalPD (g.herm t)).posSemidef (thermalMass (g.herm t)) ne.symm
  rw [← thermalValue (g.herm t)] at u
  rw [← thermalValue (g.herm s)] at v
  simp only [Matrix.mul_smul,trace_smul,smul_eq_mul] at u v
  apply (div_lt_div_iff_of_pos_right g.pos).mpr
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr l.le)
  linarith

end SignalRead.Extension
