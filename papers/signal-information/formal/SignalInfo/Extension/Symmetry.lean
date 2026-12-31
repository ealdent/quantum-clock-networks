import SignalInfo.Extension.Thermal

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

variable {A : RMat (Fin n)}

theorem heatNonneg (a : A.IsHermitian) (o : Off A) [NeZero n] (i j : Fin n) :
    0 ≤ thermal A i j :=
  mul_nonneg (inv_pos.mpr (realExpPD a).trace_pos).le (realExpNN o i j)

/-- Sharpness in the closing remark of Appendix A. -/
theorem sharpDual [NeZero n] (a : A.IsHermitian) (o : Off A) :
    ∃ p : Fin n → ℝ, ∃ hp : ∀ i, 0 < p i, ∑ i, p i = 1 ∧
      ∃ x : Vectors n n, ∃ u : SignalLab.Units x, (∀ i j, (x i j).im = 0) ∧
        (pureSignals u).chi hp = cert p (fidelities (pureSignals u)) A := by
  let p := fun i => thermal A i i
  have hp (i) : 0 < p i := by
    have h := (thermalPD a).2 (Pi.single i 1) (by simp)
    have t : star (Pi.single i (1:ℝ) : Fin n → ℝ) = Pi.single i 1 := by ext; simp [Pi.single_apply]
    simpa [t,p] using h
  have sp : ∑ i, p i = 1 := thermalMass a
  have g : thermal A ∈ Feasible p (fun _ _ => 0) :=
    ⟨(thermalPD a).posSemidef,fun _ => rfl,fun i j _ => by simpa using heatNonneg a o i j⟩
  obtain ⟨x,u,r,k,_,v⟩ := real_signals hp sp g
  refine ⟨p,hp,sp,x,u,r,?_⟩
  have t : (thermal A*A).trace = price p (fidelities (pureSignals u)) A := by
    apply priced g.2.1 a
    intro i j _
    rw [fidelities,pure_root,closeness,← gram_norm hp,k,toComplex,Matrix.map_apply,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (heatNonneg a o i j),sub_self,mul_zero]
  rw [v,cert,← t]
  exact eq_sub_of_add_eq (thermalValue a)

/-- A finite regular simple graph. Edge transitivity concerns unordered pairs. -/
structure TransitiveGraph (A : RMat (Fin n)) (d : ℝ) : Prop where
  sym : A.IsHermitian
  diag : ∀ i, A i i = 0
  simple : ∀ i j, A i j = 0 ∨ A i j = 1
  degree : ∀ i, ∑ j, A i j = d
  pos : 0 < d
  vertices : ∀ i j, ∃ e : Equiv.Perm (Fin n), (∀ k l, A (e k) (e l) = A k l) ∧ e i = j
  edges : ∀ i j k l, A i j = 1 → A k l = 1 →
    ∃ e : Equiv.Perm (Fin n), (∀ a b, A (e a) (e b) = A a b) ∧
      ((e i = k ∧ e j = l) ∨ (e i = l ∧ e j = k))

theorem heatPerm (e : Equiv.Perm (Fin n)) (a : ∀ i j, A (e i) (e j) = A i j)
    (t : ℝ) (i j : Fin n) : thermal (t • A) (e i) (e j) = thermal (t • A) i j := by
  let L := reindexAlgEquiv ℝ ℝ e.symm
  have h : L A = A := by ext i j; exact a i j
  have c : Continuous L := L.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have r : L (thermal (t • A)) = thermal (t • A) := by
    rw [thermal,map_smul,NormedSpace.map_exp ℝ L c,map_smul,h]
  exact congrFun (congrFun r i) j

variable [NeZero n] {Dg : ℝ}

omit [NeZero n] in
theorem TransitiveGraph.herm (g : TransitiveGraph A Dg) (t : ℝ) :
    (t • A).IsHermitian := by rw [IsHermitian,conjTranspose_smul,star_trivial,g.sym.eq]

theorem TransitiveGraph.vertex (g : TransitiveGraph A Dg) (t : ℝ) (i : Fin n) :
    thermal (t • A) i i = uniform n i := by
  have k (j) : thermal (t • A) j j = thermal (t • A) i i := by
    obtain ⟨e,m,rfl⟩ := g.vertices i j
    exact heatPerm e m t i i
  have u := thermalMass (g.herm t)
  simp only [Matrix.trace,diag_apply,k,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
  exact (eq_div_iff cardPos.ne').mpr ((mul_comm _ _).trans u)

end SignalRead.Extension
