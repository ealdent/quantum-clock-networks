import SliceStoneWeak

/-! # Self-adjoint generator and uniqueness of its graph -/
noncomputable section
namespace ADM.Slice.GroupLaw
open Set Filter Pair MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : ℝ → Op E}

variable [CompleteSpace E]

/-- The domain is exactly the strong differentiability domain at zero. -/
def hamiltonian (hu : GroupLaw U)
    (hd : Dense {v | ∃ w, HasDerivAt (fun s => U s v) w 0}) : Hamiltonian E where
  D := domain U
  H := energy U
  dense := hd
  symm := hu.symmetric
  maximal := hu.maximal hd

theorem hamiltonian_deriv (hu : GroupLaw U)
    (hd : Dense {v | ∃ w, HasDerivAt (fun s => U s v) w 0})
    (x : ↥(hu.hamiltonian hd).D) (t : ℝ) :
    HasDerivAt (fun s => U s x.val)
      ((-Complex.I) • U t ((hu.hamiltonian hd).H x)) t :=
  hu.orbit_deriv x t

theorem stone (hu : GroupLaw U)
    (hd : Dense {x | ∃ w, HasDerivAt (fun s => U s x) w 0}) :
    ∃ K : Hamiltonian E, ∀ x : ↥K.D, ∀ t,
      HasDerivAt (fun s => U s x.val) ((-Complex.I) • U t (K.H x)) t :=
  ⟨hu.hamiltonian hd, hu.hamiltonian_deriv hd⟩

/-- Every other self-adjoint generator with this orbit derivative at zero
has exactly the same graph. The reverse implication uses maximality. -/
theorem graph_iff (hu : GroupLaw U) (K : Hamiltonian E)
    (hK : ∀ u : ↥K.D, HasDerivAt (fun s => U s u.val) ((-Complex.I) • K.H u) 0)
    (x y : E) :
    (∃ u : ↥K.D, u.val = x ∧ K.H u = y) ↔
      HasDerivAt (fun s => U s x) ((-Complex.I) • y) 0 := by
  constructor
  · rintro ⟨u,rfl,rfl⟩
    exact hK u
  · intro hx
    apply K.maximal
    intro u
    have hd := (hK u).inner ℂ hx
    have hh : (fun t => ⟪U t u.val, U t x⟫_ℂ) = fun _ => ⟪u.val,x⟫_ℂ :=
      funext fun t => hu.inner t u.val x
    rw [hh, hu.zero, ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply,
      inner_smul_left, inner_smul_right, map_neg, Complex.conj_I, neg_neg] at hd
    have he := hd.unique (hasDerivAt_const 0 _)
    rw [neg_mul, neg_add_eq_sub, ← mul_sub] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left Complex.I_ne_zero)

theorem hamiltonian_graph (hu : GroupLaw U)
    (hd : Dense {v | ∃ w, HasDerivAt (fun s => U s v) w 0}) (x y : E) :
    (∃ u : ↥(hu.hamiltonian hd).D, u.val = x ∧ (hu.hamiltonian hd).H u = y) ↔
      HasDerivAt (fun s => U s x) ((-Complex.I) • y) 0 := by
  apply hu.graph_iff
  intro v
  simpa only [hu.zero,ContinuousLinearMap.one_apply] using hu.hamiltonian_deriv hd v 0

#print axioms stone
#print axioms graph_iff
#print axioms hamiltonian_graph

end ADM.Slice.GroupLaw
