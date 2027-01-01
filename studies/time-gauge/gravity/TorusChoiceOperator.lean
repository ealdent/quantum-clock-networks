import TorusChoiceMatrix

/-! # A second physical evolution with the very same cutoff error -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Choice
open TorusSpace Wheeler Filter Set MeasureTheory
open LatticeCharge (Site)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral ket ket_unit vacuum vacuum_unit End)
open scoped Topology ContDiff Real InnerProductSpace ComplexConjugate ENNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

open AntiWick (Invariant)
open AntiWick.Infinite (operator operator_inner weak_integrable physical physical_apply embed)

theorem add_meas (f : Labels → ℝ) (hf : Measurable f) (a : ℝ) (i : Fin 5) :
    Measurable (fun z => f z + bump b ρ a i z) := by
  letI := AntiWick.Infinite.allMode_countable
  exact hf.add (bump_continuous b ρ a i).measurable

theorem add_bd (f : Labels → ℝ) {C : ℝ} (hb : ∀ z, |f z| ≤ C) (a : ℝ)
    (i : Fin 5) (z : Labels) : |f z + bump b ρ a i z| ≤ C + 1 :=
  (abs_add_le _ _).trans (add_le_add (hb z) (bump_bound b ρ a i z))

theorem add_inv (f : Labels → ℝ)
    (hi : ∀ j : I, Invariant (AntiWick.Infinite.component j) f) (a : ℝ) (i : Fin 5)
    (j : I) : Invariant (AntiWick.Infinite.component j) (fun z => f z + bump b ρ a i z) := by
  intro t z
  exact congrArg₂ (· + ·) (hi j t z) (bump_invariant b ρ a i j t z)

theorem add_physical (f : Labels → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : ∀ z, |f z| ≤ C)
    (hi : ∀ j : I, Invariant (AntiWick.Infinite.component j) f) (a : ℝ) (i : Fin 5) :
    physical f hf hC hi + perturb b ρ a i =
      physical (fun z => f z + bump b ρ a i z) (add_meas b ρ f hf a i)
        (add_bd b ρ f hC a i) (add_inv b ρ f hi a i) := by
  have hm : Measurable (bump b ρ a i) := by
    letI := AntiWick.Infinite.allMode_countable
    exact (bump_continuous b ρ a i).measurable
  apply ContinuousLinearMap.ext
  intro y
  apply Subtype.ext
  rw [ContinuousLinearMap.add_apply,Submodule.coe_add,perturb,
    physical_apply,physical_apply,physical_apply]
  apply ext_inner_left ℂ
  intro x
  rw [inner_add_right,operator_inner,operator_inner,operator_inner,
    ← integral_add (weak_integrable f hf hC x y.val)
      (weak_integrable _ hm (bump_bound b ρ a i) x y.val)]
  refine integral_congr_ae ?_
  filter_upwards with z
  rw [Complex.ofReal_add]
  ring

def shift (a : ℝ) (i : Fin 5) (A : Path ↥neutral) : Path ↥neutral :=
  ⟨fun r => A.H r + perturb b ρ a i,A.continuous.add continuous_const,
    fun r => (A.hermitian r).add (perturb_hermitian b ρ a i)⟩

variable (ha : Window u a) (i : Fin 5)

def alternative (ha : Window u a) (i : Fin 5) : Path ↥neutral :=
  shift b ρ a i (continuum b ρ ha)

def sections (ha : Window u a) (i : Fin 5) (S : Finset Site) : Path ↥neutral :=
  shift b ρ a i (cylinder b ρ ha S)

theorem alternative_quantized (r : ℝ) :
    (alternative b ρ ha i).H r =
      physical (exterior b ρ ha i (time s a r))
        (add_meas b ρ _ (symbol_measurable b ρ ha (time_mem ha.pos s r) b.unit) a i)
        (add_bd b ρ _ (global_bound b ρ ha (time_mem ha.pos s r) b.unit) a i)
        (add_inv b ρ _ (invariant b ρ ha (time_mem ha.pos s r)) a i) :=
  add_physical b ρ _ (symbol_measurable b ρ ha (time_mem ha.pos s r) b.unit)
    (global_bound b ρ ha (time_mem ha.pos s r) b.unit)
    (invariant b ρ ha (time_mem ha.pos s r)) a i

def partExterior (ha : Window u a) (i : Fin 5) (S : Finset Site) (r : ℝ) (z : Labels) :=
  part b ρ ha S b.unit r z + bump b ρ a i z

theorem part_formula (S : Finset Site) (r : ℝ) (z : Labels) :
    partExterior b ρ ha i S r z =
      u.finiteH S (restrict a (TorusQuantum.decode b ρ S (r,z ∘ embed S))) +
        gate a (TorusQuantum.shearQ b ρ (z ∘ embed S) i) := by
  rw [partExterior,section_formula,bump_cylinder b ρ a i S]

theorem sections_quantized (S : Finset Site) (r : ℝ) :
    (sections b ρ ha i S).H r =
      physical (partExterior b ρ ha i S (time s a r))
        (add_meas b ρ _ (section_measurable b ρ ha (time_mem ha.pos s r) S b.unit) a i)
        (add_bd b ρ _ (section_bound b ρ ha (time_mem ha.pos s r) S b.unit) a i)
        (add_inv b ρ _ (section_invariant b ρ ha (time_mem ha.pos s r) S) a i) :=
  add_physical b ρ _ (section_measurable b ρ ha (time_mem ha.pos s r) S b.unit)
    (section_bound b ρ ha (time_mem ha.pos s r) S b.unit)
    (section_invariant b ρ ha (time_mem ha.pos s r) S) a i

theorem same_error (S : Finset Site) (r : ℝ) :
    (sections b ρ ha i S).H r - (alternative b ρ ha i).H r =
      finite b ρ ha S r - energy b ρ ha r :=
  add_sub_add_right_eq_sub _ _ _

theorem generator_limit :
    ∀ ε > 0, ∀ᶠ S in atTop, ∀ (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (r : ℝ),
      ‖(sections b ρ ha i S).H r - (alternative b ρ ha i).H r‖ < ε := by
  intro ε hε
  filter_upwards [energy_limit ha ε hε] with S hS b ρ r
  rw [same_error]
  exact hS b ρ r

theorem flow_limit (l h : ℝ) :
    ∀ ε > 0, ∀ᶠ S in atTop, ∀ x ∈ Icc l h, ∀ y ∈ Icc l h,
      ‖(sections b ρ ha i S).U (rate b c) x y - (alternative b ρ ha i).U (rate b c) x y‖ +
      ‖deriv ((sections b ρ ha i S).U (rate b c) x) y -
        deriv ((alternative b ρ ha i).U (rate b c) x) y‖ < ε := by
  refine (alternative b ρ ha i).uniform_graph (rate b c) (sections b ρ ha i) ?_
  intro ε hε
  filter_upwards [generator_limit ha i ε hε] with S hS t _
  exact hS b ρ t

#print axioms alternative_quantized
#print axioms part_formula
#print axioms sections_quantized
#print axioms same_error
#print axioms generator_limit
#print axioms flow_limit

end ADM.Quantum.TorusAtlas.Clip.Choice
