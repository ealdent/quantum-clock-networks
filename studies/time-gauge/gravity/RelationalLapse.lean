import RelationalContinuum
import Sloped

/- Vacuum Bianchi I with a positive lapse. x consists of two anisotropy
   momenta, p is conjugate to logarithmic volume and z is log lapse.
   The second symmetry translates z. We choose the positive p branch
   and the reduced L²(d²x) norm. Neither choice follows from the algebra. -/
noncomputable section
namespace Relational.Continuum
open MeasureTheory Filter Kasner Stretched
open scoped InnerProductSpace Topology ComplexConjugate

def ω (x : Pair) := x.1 ^ 2 + x.2 ^ 2
def a (y : Pair) := Real.exp y.2
def b (y : Pair) := -(Real.exp y.2) * y.1 ^ 2
def radius (x : Pair) := Real.sqrt (ω x)

theorem cω : Continuous ω := by unfold ω; fun_prop
theorem ca : Continuous a := by unfold a; fun_prop
theorem cb : Continuous b := by unfold b; fun_prop
theorem cr : Continuous radius := cω.sqrt

theorem constraint (x : Pair) (p z : ℝ) :
    total ω a b (x, (p, z)) = Real.exp z * (x.1 ^ 2 + x.2 ^ 2 - p ^ 2) := by
  unfold total ω a b
  ring

theorem on_shell (x : Pair) (z : ℝ) : total ω a b (x, (radius x, z)) = 0 := by
  rw [constraint, radius, Real.sq_sqrt (by unfold ω; positivity)]
  simp [ω]

abbrev V := flow (μ := μ.prod μ) (total_cont cω ca cb)
def move (t : ℝ) (q : Pair × Pair) : Pair × Pair := (q.1, (q.2.1, q.2.2 + t))

def shift (t : ℝ) : Joint →ₗ[ℂ] Joint where
  toFun d := ⟨fun q => d (move t q), d.2.1.comp (by unfold move; fun_prop),
    d.2.2.comp_homeomorph ((Homeomorph.refl Pair).prodCongr
      ((Homeomorph.refl ℝ).prodCongr (Homeomorph.addRight t)))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def U (t : ℝ) : Joint →ₗᵢ[ℂ] Joint :=
  LinearMap.isometryOfInner (shift t) fun d e => by
    rw [inner_eq, inner_eq]
    let T := (Homeomorph.refl Pair).prodCongr ((Homeomorph.refl ℝ).prodCongr (Homeomorph.addRight t))
    have m : MeasurePreserving T (μ.prod μ) (μ.prod μ) :=
      (MeasurePreserving.id μ).prod ((MeasurePreserving.id volume).prod (measurePreserving_add_right volume t))
    exact m.integral_comp T.measurableEmbedding (fun q => conj (d q) * e q)

theorem shift_at (t : ℝ) (d : Joint) (q : Pair × Pair) : U t d q = d (move t q) := rfl

theorem shifts : Motion U where
  none d := Kasner.ext fun q => by simp [shift_at, move]
  add s t d := Kasner.ext fun q => by simp [shift_at, move, add_assoc]
  cont d := by
    rw [continuous_iff_continuousAt]
    intro t
    have c : Continuous fun s => ⟪U s d, U t d⟫_ℂ := by
      have e : (fun s => ⟪U s d, U t d⟫_ℂ) = fun s =>
          ∫ q in tsupport (U t d), conj (d (move s q)) * U t d q ∂(μ.prod μ) := funext fun s => by
        rw [inner_eq, setIntegral_eq_integral_of_forall_compl_eq_zero]
        · rfl
        · intro q hq; rw [image_eq_zero_of_notMem_tsupport hq, mul_zero]
      rw [e]
      refine continuous_parametric_integral_of_continuous ?_ (U t d).2.2
      exact (Complex.continuous_conj.comp (d.2.1.comp (by unfold move; fun_prop))).mul
        ((U t d).2.1.comp continuous_snd)
    have n : ∀ s, ‖U s d - U t d‖ ^ 2 = 2 * ‖d‖ ^ 2 - 2 * (⟪U s d, U t d⟫_ℂ).re := fun s => by
      rw [@norm_sub_sq ℂ, (U s).norm_map, (U t).norm_map]
      show ‖d‖ ^ 2 - 2 * (⟪U s d, U t d⟫_ℂ).re + ‖d‖ ^ 2 = _
      ring
    have z : Tendsto (fun s => ‖U s d - U t d‖ ^ 2) (𝓝 t) (𝓝 0) := by
      have : Continuous fun s => ‖U s d - U t d‖ ^ 2 := by
        simp only [n]
        exact continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp c))
      simpa using this.tendsto t
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using z.sqrt

/-- Primary log-lapse translations dilate the rescaled Hamiltonian constraint. -/
theorem affine : Stretches U V 1 where
  first := shifts
  second := motion _
  rate := one_ne_zero
  stretch t s d := Kasner.ext fun q => by
    rw [shift_at, flow_at, flow_at, shift_at, one_mul]
    congr 2
    simp only [move, total, a, b, Real.exp_add]
    ring

def weight (z : ℝ) : ℂ := (Real.exp (-z / 2) : ℂ)
def shell (x : Pair) (z : ℝ) : Pair × Pair := (x, (radius x, z))
def value (d : Joint) (x : Pair) := ∫ z : ℝ, weight z * d (shell x z)

theorem integrand (d : Joint) :
    Continuous fun q : Pair × ℝ => weight q.2 * d (shell q.1 q.2) := by
  unfold shell weight
  exact Continuous.mul (by fun_prop) (d.2.1.comp
    (continuous_fst.prodMk ((cr.comp continuous_fst).prodMk continuous_snd)))

def zCoord (q : Pair × Pair) : ℝ := q.2.2
theorem cz : Continuous zCoord := continuous_snd.snd

theorem value_zero (d : Joint) (x : Pair) (z : ℝ) (h : z ∉ zCoord '' tsupport d) :
    weight z * d (shell x z) = 0 := by
  have s : shell x z ∉ tsupport d := fun e => h ⟨_, e, rfl⟩
  rw [image_eq_zero_of_notMem_tsupport s, mul_zero]

theorem value_integrable (d : Joint) (x : Pair) :
    Integrable (fun z : ℝ => weight z * d (shell x z)) :=
  ((integrand d).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (d.2.2.image cz) (value_zero d x))

theorem value_cont (d : Joint) : Continuous (value d) := by
  have e : value d = fun x => ∫ z in zCoord '' tsupport d, weight z * d (shell x z) := by
    funext x
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (value_zero d x)).symm
  rw [e]
  exact continuous_parametric_integral_of_continuous (integrand d) (d.2.2.image cz)

theorem value_support (d : Joint) : HasCompactSupport (value d) :=
  HasCompactSupport.intro (d.2.2.image continuous_fst) fun x hx => by
    have e : ∀ z, d (shell x z) = 0 := fun z => image_eq_zero_of_notMem_tsupport
      (fun h => hx ⟨shell x z, h, rfl⟩)
    simp [value, e]

/-- Positive-branch restriction with the modular weight along log lapse. -/
def η : Joint →ₗ[ℂ] Wave where
  toFun d := ⟨value d, value_cont d, value_support d⟩
  map_add' d e := Kasner.ext fun x => by
    show value (d + e) x = value d x + value e x
    simp only [value, add_at, mul_add]
    exact integral_add (value_integrable _ _) (value_integrable _ _)
  map_smul' z d := Kasner.ext fun x => by
    show value (z • d) x = z * value d x
    rw [value, value, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => mul_left_comm _ _ _)

theorem η_at (d : Joint) (x : Pair) : η d x = ∫ z : ℝ, weight z * d (shell x z) := rfl

theorem η_energy (s : ℝ) (d : Joint) : η (V s d) = η d := by
  refine Kasner.ext fun x => ?_
  rw [η_at, η_at]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  beta_reduce
  rw [flow_at, shell, on_shell, mul_zero, phase_zero, one_mul]

theorem η_lapse (t : ℝ) (d : Joint) : η (U t d) = (Real.exp (t / 2) : ℂ) • η d := by
  refine Kasner.ext fun x => ?_
  rw [η_at, smul_at, η_at, ← integral_add_right_eq_self
    (fun z => weight z * d (shell x z)) t, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  beta_reduce
  rw [shift_at, ← mul_assoc, weight, weight, ← Complex.ofReal_mul, ← Real.exp_add,
    show t / 2 + -(z + t) / 2 = -z / 2 by ring]
  rfl

/-- A unit packet has strictly positive lapse expectation. -/
theorem rate {g : Wave} (unit : ‖g‖ = 1) : 0 < mean g a := by
  have c : Continuous fun y => a y * ‖g y‖ ^ 2 := ca.mul (g.2.1.norm.pow 2)
  have i : Integrable (fun y => a y * ‖g y‖ ^ 2) μ :=
    c.integrable_of_hasCompactSupport
      (g.2.2.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)).mul_left
  have p : ∀ y, 0 ≤ a y * ‖g y‖ ^ 2 := fun y => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  refine lt_of_le_of_ne (integral_nonneg p) fun e => ?_
  have h := (c.ae_eq_iff_eq μ continuous_const).mp ((integral_eq_zero_iff_of_nonneg p i).mp e.symm)
  have zero : g = 0 := Kasner.ext fun y =>
    norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp
      ((mul_eq_zero.mp (congrFun h y)).resolve_left (Real.exp_pos _).ne'))
  rw [zero, norm_zero] at unit
  exact zero_ne_one unit

#print axioms affine
#print axioms η_energy
#print axioms η_lapse
#print axioms rate
end Relational.Continuum
