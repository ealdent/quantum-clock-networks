import SplitRecoveryDense

/-! # Test moment hypotheses and the cutoff adjoint equation -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 700000
variable {β κ : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {x y : ℕ → H} {v : H}

structure Realizes (J : Poly β κ → H) : Prop where
  inner : ∀ u w, ⟪J u,J w⟫_ℂ = gram u w
  dense : DenseRange J

/-- A is the already rescaled cutoff sequence. Bounds can depend on the test. -/
structure Moments (A : ℕ → Op β κ) (V : ℝ) : Prop where
  positive : 0 < V
  symmetric : Energy.Symmetric A
  second : ∀ u w, Tendsto (fun j => gram u ((A j * A j) w)) atTop (𝓝 ((V:ℂ) * gram u w))
  fourth : ∀ u, ∃ C : ℝ, ∀ᶠ j in atTop,
    (gram ((A j * A j) u) ((A j * A j) u)).re ≤ C

def Centered (A : ℕ → Op β κ) : Prop :=
  ∀ u w, Tendsto (fun j => gram u (A j w)) atTop (𝓝 0)

/-- At each cutoff x and y may be arbitrary vectors satisfying this weak equation.
Any symmetric extension of the polynomial action satisfies it on its domain. -/
def Graph (J : Poly β κ → H) (A : ℕ → Op β κ) (x y : ℕ → H) : Prop :=
  ∀ j u, ⟪J u,y j⟫_ℂ = ⟪J (A j u),x j⟫_ℂ

theorem Realizes.norm_sq (hJ : Realizes J) (u : Poly β κ) :
    ‖J u‖ ^ 2 = (gram u u).re := by
  rw [←hJ.inner]
  exact (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm

theorem Realizes.polynomial_graph (hJ : Realizes J) (hs : Energy.Symmetric A)
    (u : ℕ → Poly β κ) : Graph J A (fun j => J (u j)) (fun j => J (A j (u j))) := by
  intro j w
  rw [hJ.inner,hJ.inner,hs j]

theorem Moments.first_norm (h : Moments A V) (hJ : Realizes J) (u : Poly β κ) :
    Tendsto (fun j => ‖J (A j u)‖) atTop (𝓝 (Real.sqrt V * ‖J u‖)) := by
  have he : Tendsto (fun j => ‖J (A j u)‖^2) atTop (𝓝 (V * ‖J u‖^2)) := by
    have hh := (Complex.continuous_re.tendsto _).comp (h.second u u)
    simp only [Function.comp_def,Complex.re_ofReal_mul] at hh
    simp only [hJ.norm_sq,h.symmetric _ u]
    exact hh
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul h.positive.le] using he.sqrt

theorem Moments.square_bounded (h : Moments A V) (hJ : Realizes J) (u : Poly β κ) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ‖J ((A j * A j) u)‖ ≤ C := by
  obtain ⟨C,hC⟩ := h.fourth u
  refine ⟨Real.sqrt C,?_⟩
  filter_upwards [hC] with j hj
  rw [←Real.sqrt_sq (norm_nonneg _),hJ.norm_sq]
  exact Real.sqrt_le_sqrt hj

theorem Moments.moving_square (h : Moments A V) (hJ : Realizes J)
    (hx : Tendsto x atTop (𝓝 v)) (u : Poly β κ) :
    Tendsto (fun j => ⟪J ((A j * A j) u),x j⟫_ℂ) atTop (𝓝 ((V:ℂ) * ⟪J u,v⟫_ℂ)) := by
  have he (w : H) : ⟪(V:ℂ) • J u,w⟫_ℂ = (V:ℂ) * ⟪J u,w⟫_ℂ := by
    rw [inner_smul_left,Complex.conj_ofReal]
  rw [←he]
  apply moving hJ.dense (h.square_bounded hJ u) _ hx
  intro w
  rw [he,hJ.inner]
  refine (h.second u w).congr' ?_
  filter_upwards with j
  rw [hJ.inner,Module.End.mul_apply,Module.End.mul_apply,h.symmetric j,h.symmetric j]

theorem Moments.moving_first (h : Moments A V) (hJ : Realizes J) (h₁ : Centered A)
    (hx : Tendsto x atTop (𝓝 v)) (u : Poly β κ) :
    Tendsto (fun j => ⟪J (A j u),x j⟫_ℂ) atTop (𝓝 0) := by
  rw [←inner_zero_left (𝕜:=ℂ) v]
  refine moving hJ.dense (h.first_norm hJ u).isBoundedUnder_le.eventually_le ?_ hx
  intro w
  rw [inner_zero_left]
  refine (h₁ u w).congr' ?_
  filter_upwards with j
  rw [hJ.inner,h.symmetric j]

#print axioms Realizes
#print axioms Moments
#print axioms Centered
#print axioms Graph
#print axioms Realizes.norm_sq
#print axioms Realizes.polynomial_graph
#print axioms Moments.first_norm
#print axioms Moments.square_bounded
#print axioms Moments.moving_square
#print axioms Moments.moving_first
end ADM.SplitWick.Recovery
