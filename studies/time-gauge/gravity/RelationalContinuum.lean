import Relational
import Stretched
import Mathlib.MeasureTheory.Integral.Prod

/- An infinite-rank clock. These are spaces of continuous compactly supported
   wave functions with their L² inner products, as in Kasner. A pair x labels
   the rest, a pair y the clock. The two copies have distinct physical roles.
   Reading the clock uses the same horizontal rule as for finite rank. -/
noncomputable section
namespace Relational.Continuum
open MeasureTheory Filter Kasner Typical Carried Lawful Stretched
open scoped InnerProductSpace Topology ComplexConjugate

abbrev Pair := ℝ × ℝ
abbrev μ : Measure Pair := (volume : Measure ℝ).prod (volume : Measure ℝ)
abbrev Wave := State μ
abbrev Joint := State (μ.prod μ)

/-- Attach a specified normalized clock wave packet to an arbitrary rest state. -/
def pack (g : Wave) : Wave →ₗ[ℂ] Joint where
  toFun v := ⟨fun q => v q.1 * g q.2, (v.2.1.comp continuous_fst).mul (g.2.1.comp continuous_snd),
    HasCompactSupport.intro (v.2.2.prod g.2.2) fun q h => by
      by_contra n
      exact h ⟨subset_tsupport _ (left_ne_zero_of_mul n), subset_tsupport _ (right_ne_zero_of_mul n)⟩⟩
  map_add' _ _ := Kasner.ext fun _ => add_mul _ _ _
  map_smul' _ _ := Kasner.ext fun _ => mul_assoc _ _ _

theorem pack_at (g v : Wave) (q : Pair × Pair) : pack g v q = v q.1 * g q.2 := rfl

def pair (g : Wave) (d : Joint) (x : Pair) : ℂ := ∫ y, conj (g y) * d (x, y) ∂μ

theorem pair_ok (g : Wave) (d : Joint) (x : Pair) : Integrable (fun y => conj (g y) * d (x, y)) μ :=
  ((Complex.continuous_conj.comp g.2.1).mul (d.2.1.comp (by fun_prop))).integrable_of_hasCompactSupport
    ((g.2.2.comp_left (g := conj) (map_zero _)).mul_right)

theorem pair_cont (g : Wave) (d : Joint) : Continuous (pair g d) := by
  have e : pair g d = fun x => ∫ y in tsupport g, conj (g y) * d (x, y) ∂μ := by
    funext x
    apply Eq.symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    rw [image_eq_zero_of_notMem_tsupport hy, map_zero, zero_mul]
  rw [e]
  refine continuous_parametric_integral_of_continuous ?_ g.2.2
  exact (Complex.continuous_conj.comp (g.2.1.comp continuous_snd)).mul d.2.1

theorem pair_support (g : Wave) (d : Joint) : HasCompactSupport (pair g d) :=
  HasCompactSupport.intro (d.2.2.image continuous_fst) fun x hx => by
    have e : ∀ y : Pair, d (x, y) = 0 := fun y => image_eq_zero_of_notMem_tsupport
      (fun h => hx ⟨(x,y), h, rfl⟩)
    simp [pair, e]

/-- The adjoint of the packet embedding, still on the test space. -/
def sample (g : Wave) : Joint →ₗ[ℂ] Wave where
  toFun d := ⟨pair g d, pair_cont g d, pair_support g d⟩
  map_add' d e := Kasner.ext fun x => by
    show pair g (d + e) x = pair g d x + pair g e x
    simp only [pair, add_at, mul_add]
    exact integral_add (pair_ok _ _ _) (pair_ok _ _ _)
  map_smul' z d := Kasner.ext fun x => by
    show pair g (z • d) x = z * pair g d x
    rw [pair, pair, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => mul_left_comm _ _ _)

theorem sample_at (g : Wave) (d : Joint) (x : Pair) : sample g d x = pair g d x := rfl

theorem adjoint (g v : Wave) (d : Joint) : ⟪pack g v, d⟫_ℂ = ⟪v, sample g d⟫_ℂ := by
  rw [inner_eq, inner_eq, integral_prod _ (whole (pack g v) d)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [sample_at, pair, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [pack_at, map_mul, mul_assoc]

theorem sample_pack (g h v : Wave) : sample g (pack h v) = ⟪g, h⟫_ℂ • v := by
  refine Kasner.ext fun x => ?_
  rw [sample_at, pair, smul_at, inner_eq, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [pack_at]; ring

theorem packet_unit {g : Wave} (unit : ‖g‖ = 1) (v : Wave) : sample g (pack g v) = v := by
  rw [sample_pack, inner_self_eq_norm_sq_to_K, unit]
  simp

def embed {g : Wave} (unit : ‖g‖ = 1) : Wave →ₗᵢ[ℂ] Joint :=
  LinearMap.isometryOfInner (pack g) fun x y => by rw [adjoint, packet_unit unit]

theorem embed_at {g : Wave} (unit : ‖g‖ = 1) (v : Wave) : embed unit v = pack g v := rfl

/-- Mean in one packet, for a real multiplier. -/
def mean (g : Wave) (a : Pair → ℝ) : ℝ := ∫ y, a y * ‖g y‖ ^ 2 ∂μ

theorem mean_inner (g : Wave) {a : Pair → ℝ} (ca : Continuous a) :
    ⟪g, energy ca g⟫_ℂ = (mean g a : ℂ) := by
  rw [inner_eq, mean, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [energy_at, mul_left_comm, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]

variable {ω a b : Pair → ℝ}

def total (ω a b : Pair → ℝ) (q : Pair × Pair) : ℝ := a q.2 * ω q.1 + b q.2
def reduced (g : Wave) (ω a b : Pair → ℝ) (x : Pair) : ℝ := mean g a * ω x + mean g b

theorem total_cont (cω : Continuous ω) (ca : Continuous a) (cb : Continuous b) :
    Continuous (total ω a b) := by unfold total; fun_prop

theorem reduced_cont (g : Wave) (cω : Continuous ω) (a b : Pair → ℝ) :
    Continuous (reduced g ω a b) := by unfold reduced; fun_prop

/-- The rate and the additive energy shift are computed from the packet. -/
theorem compressed (g v : Wave) (cω : Continuous ω) (ca : Continuous a) (cb : Continuous b) :
    sample g (energy (total_cont cω ca cb) (pack g v)) = energy (reduced_cont g cω a b) v := by
  have e : energy (total_cont cω ca cb) (pack g v) =
      pack (energy ca g) (energy cω v) + pack (energy cb g) v := by
    refine Kasner.ext fun q => ?_
    simp only [energy_at, add_at, pack_at, total, Complex.ofReal_add, Complex.ofReal_mul]; ring
  rw [e, map_add, sample_pack, sample_pack, mean_inner, mean_inner]
  refine Kasner.ext fun x => ?_
  simp only [add_at, smul_at, energy_at, reduced, Complex.ofReal_add, Complex.ofReal_mul]; ring

variable {g : Wave} (unit : ‖g‖ = 1) {V : ℝ → Joint →ₗᵢ[ℂ] Joint}

/-- At the origin the clock question projects onto the chosen packet.
    The family is its orbit under the total constraint. -/
def query (g : Wave) (V : ℝ → Joint →ₗᵢ[ℂ] Joint) (t : ℝ) : Joint →ₗ[ℂ] Joint :=
  (V t).toLinearMap ∘ₗ pack g ∘ₗ sample g ∘ₗ (V (-t)).toLinearMap

theorem query_at (g : Wave) (t : ℝ) (x : Joint) :
    query g V t x = V t (pack g (sample g (V (-t) x))) := rfl

theorem query_zero (g : Wave) (m : Motion V) (x : Joint) :
    query g V 0 x = pack g (sample g x) := by rw [query_at, neg_zero, m.none, m.none]

include unit in
theorem projects (m : Motion V) : Asks (query g V) where
  twice t x := by rw [query_at g t (query g V t x), query_at, m.forth, packet_unit unit]
  both t x y := by
    rw [query_at, query_at, m.turn, adjoint, ← inner_conj_symm x, m.turn, adjoint, inner_conj_symm]

theorem covariant (g : Wave) (m : Motion V) : Moves (query g V) V where
  none := m.none
  add := m.add
  shift t s x := by
    rw [query_at, query_at, ← m.add, ← m.add, show -(s + t) + t = -s by ring, add_comm t s]

theorem motion {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
    {F : X → ℝ} (c : Continuous F) : Motion (flow (μ := ν) c) :=
  have w := world (μ := ν) c (ψ := 0) fun _ _ => rfl
  ⟨w.none, w.add, w.cont⟩

/-- The horizontal frame for the clock question. -/
def transported (cω : Continuous ω) (ca : Continuous a) (cb : Continuous b) (t : ℝ) :
    Wave →ₗᵢ[ℂ] Joint := (flow (total_cont cω ca cb) t).comp
      ((embed unit).comp (flow (reduced_cont g cω a b) (-t)))

theorem horizontal (cω : Continuous ω) (ca : Continuous a) (cb : Continuous b) :
    Rule (query g (flow (total_cont cω ca cb))) Set.univ (transported unit cω ca cb) := by
  let V := flow (μ := μ.prod μ) (total_cont cω ca cb)
  let W := flow (μ := μ) (reduced_cont g cω a b)
  let A : Wave → Joint := fun v => -Complex.I • energy (total_cont cω ca cb) (pack g v)
  let B : Wave → Wave := fun v => -Complex.I • energy (reduced_cont g cω a b) v
  have m : Motion V := motion _
  have w : Motion W := motion _
  have e : Averaged.Energy (query g V) V (embed unit) Set.univ A B W :=
    { dense := dense_univ
      yes := fun u => by rw [query_zero _ m, embed_at, packet_unit unit]
      onto := fun x h => ⟨sample g x, by rw [query_zero _ m] at h; exact h⟩
      whole := fun u _ => (world (μ := μ.prod μ) (total_cont cω ca cb) (ψ := 0)
        fun _ _ => rfl).energy (pack g u)
      mean := fun u _ => by
        rw [query_zero _ m, embed_at]
        dsimp only [A, B]
        rw [map_smul, compressed g _ cω ca cb]
      rest := fun u _ => (world (μ := μ) (reduced_cont g cω a b) (ψ := 0) fun _ _ => rfl).energy u
      stays := fun _ _ _ => Set.mem_univ _
      none := w.none
      add := w.add }
  exact Averaged.rule (covariant _ m) m.cont e

#print axioms adjoint
#print axioms compressed
#print axioms projects
#print axioms covariant
#print axioms horizontal
end Relational.Continuum
