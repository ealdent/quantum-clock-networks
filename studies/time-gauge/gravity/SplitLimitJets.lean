import SplitLimitBase

/-!
Joint convergence in refinement and position, for every ordered collection
of spatial derivatives. No rate is assumed even when differences are nested.
-/

noncomputable section
namespace ADM.SplitLimit
open Filter Set TorusSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 320000
set_option maxRecDepth 3200

open Contact

def Joint (F : ℕ → R) (f : R) : Prop :=
  ∀ x : Point, Tendsto (fun p : ℕ × Point => eval p.2 (F p.1))
    (atTop ×ˢ 𝓝 x) (𝓝 (eval x f))

def Jets (F : ℕ → R) (f : R) : Prop :=
  ∀ is : List Axis, Joint (fun n => partials is (F n)) (partials is f)

variable {F G : ℕ → R} {f g : R}

theorem Joint.const (f : R) : Joint (fun _ => f) f :=
  fun x => ((smooth f).continuous.continuousAt (x := x)).tendsto.comp tendsto_snd

theorem Joint.add (hf : Joint F f) (hg : Joint G g) :
    Joint (fun n => F n + G n) (f+g) := by
  intro x
  simpa only [map_add] using (hf x).add (hg x)

theorem Joint.sub (hf : Joint F f) (hg : Joint G g) :
    Joint (fun n => F n - G n) (f-g) := by
  intro x
  simpa only [map_sub] using (hf x).sub (hg x)

theorem Joint.mul (hf : Joint F f) (hg : Joint G g) :
    Joint (fun n => F n * G n) (f*g) := by
  intro x
  simpa only [map_mul] using (hf x).mul (hg x)

/-- The spatial perturbation can depend on both the mesh and the evaluation point. -/
theorem Joint.move (hf : Joint F f) (x : Point)
    (v : ℕ × Point → Point) (hv : Tendsto v (atTop ×ˢ 𝓝 x) (𝓝 0)) :
    Tendsto (fun p : ℕ × Point => eval (p.2 + v p) (F p.1))
      (atTop ×ˢ 𝓝 x) (𝓝 (eval x f)) := by
  have hp : Tendsto Prod.fst (atTop ×ˢ 𝓝 x) (atTop : Filter ℕ) := tendsto_fst
  have hq : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  have hy := hq.add hv
  rw [add_zero] at hy
  have hm := hp.prodMk hy
  simpa only [Function.comp_def] using (hf x).comp hm

theorem Joint.translate (hf : Joint F f) {v : ℕ → Point} (hv : Tendsto v atTop (𝓝 0)) :
    Joint (fun n => TorusSpace.translate (v n) (F n)) f := by
  intro x
  simp only [eval_translate]
  exact hf.move x (fun p => v p.1) (hv.comp tendsto_fst)

theorem Jets.base (hf : Jets F f) : Joint F f := hf []

theorem Jets.uniform (hf : Jets F f) (is : List Axis) :
    TendstoUniformly (fun n x => eval x (partials is (F n)))
      (fun x => eval x (partials is f)) atTop :=
  KernelControl.uniform_of_joint (hf is)

theorem Jets.const (f : R) : Jets (fun _ => f) f := fun _ => Joint.const _

theorem Jets.add (hf : Jets F f) (hg : Jets G g) :
    Jets (fun n => F n + G n) (f+g) := by
  intro is
  simp only [map_add]
  exact (hf is).add (hg is)

theorem Jets.sub (hf : Jets F f) (hg : Jets G g) :
    Jets (fun n => F n - G n) (f-g) := by
  intro is
  simp only [map_sub]
  exact (hf is).sub (hg is)

theorem Jets.neg (hf : Jets F f) : Jets (fun n => -F n) (-f) := by
  simpa only [zero_sub] using (Jets.const 0).sub hf

private theorem last (is : List Axis) (i : Axis) (f : R) :
    partials (is ++ [i]) f = partials is (chart.d i f) := by
  induction is with
  | nil => rfl
  | cons j js ih => exact congrArg (chart.d j) ih

theorem Jets.d (hf : Jets F f) (i : Axis) :
    Jets (fun n => chart.d i (F n)) (chart.d i f) := by
  intro is
  simpa only [last] using hf (is ++ [i])

theorem Jets.mul (hf : Jets F f) (hg : Jets G g) :
    Jets (fun n => F n * G n) (f*g) := by
  intro is
  induction is using List.reverseRecOn generalizing F G f g with
  | nil => exact hf.base.mul hg.base
  | append_singleton js i ih =>
    simp only [last, Derivation.leibniz, smul_eq_mul, map_add]
    exact (ih hf (hg.d i)).add (ih hg (hf.d i))

theorem Jets.translate (hf : Jets F f) {v : ℕ → Point} (hv : Tendsto v atTop (𝓝 0)) :
    Jets (fun n => TorusSpace.translate (v n) (F n)) f := by
  intro is
  simp only [partials_translate]
  exact (hf is).translate hv

def center (i : Axis) (h : ℝ) (f : R) : R :=
  (2*h)⁻¹ • (translate (h • axis i) f - translate ((-h) • axis i) f)

theorem center_value (i : Axis) (h : ℝ) (hh : 0 < h) (f : R) (x : Point) :
    ∃ t : ℝ, ‖t‖ ≤ h ∧ eval x (center i h f) = eval (x + t • axis i) (chart.d i f) := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope
    (fun u => eval (x + u • axis i) f)
    (fun u => eval (x + u • axis i) (chart.d i f))
    (show -h < h by linarith)
    (fun u _ => (hasDerivAt_axis i f x u).continuousAt.continuousWithinAt)
    (fun u _ => hasDerivAt_axis i f x u)
  refine ⟨t, by rw [Real.norm_eq_abs]; exact (abs_lt.mpr ht).le, ?_⟩
  rw [he, center, map_smul, map_sub, eval_translate, eval_translate, smul_eq_mul,
    show h - -h = 2*h by ring, div_eq_mul_inv, mul_comm]

theorem Joint.center (i : Axis) (r : Radius)
    (hf : Joint (fun n => chart.d i (F n)) (chart.d i f)) :
    Joint (fun n => ADM.SplitLimit.center i (r.h n) (F n)) (chart.d i f) := by
  choose t ht he using fun (p : ℕ × Point) => center_value i (r.h p.1) (r.h_pos p.1) (F p.1) p.2
  intro x
  have ht0 : Tendsto t (atTop ×ˢ 𝓝 x) (𝓝 0) :=
    squeeze_zero_norm ht (r.small.comp tendsto_fst)
  have hv : Tendsto (fun p => t p • axis i) (atTop ×ˢ 𝓝 x) (𝓝 0) := by
    simpa only [zero_smul] using ht0.smul_const (axis i)
  simp only [he]
  exact hf.move x _ hv

theorem Jets.center (hf : Jets F f) (i : Axis) (r : Radius) :
    Jets (fun n => ADM.SplitLimit.center i (r.h n) (F n)) (chart.d i f) := by
  intro is
  have hp (a : R) (h : ℝ) :
      partials is (ADM.SplitLimit.center i h a) = ADM.SplitLimit.center i h (partials is a) := by
    simp only [ADM.SplitLimit.center, map_smul, map_sub, partials_translate]
  have hd (a : R) : partials is (chart.d i a) = chart.d i (partials is a) := by
    clear hp
    induction is with
    | nil => rfl
    | cons j js ih =>
      change chart.d j (partials js (chart.d i a)) = chart.d i (chart.d j (partials js a))
      rw [ih, chart.commute j i]
  simp only [hp, hd]
  exact Joint.center i r (F := fun n => partials is (F n)) (f := partials is f) (hf (i :: is))

#print axioms Joint.const
#print axioms Joint.add
#print axioms Joint.sub
#print axioms Joint.mul
#print axioms Joint.move
#print axioms Joint.translate
#print axioms Jets.base
#print axioms Jets.uniform
#print axioms Jets.const
#print axioms Jets.add
#print axioms Jets.sub
#print axioms Jets.neg
#print axioms Jets.d
#print axioms Jets.mul
#print axioms Jets.translate
#print axioms center_value
#print axioms Joint.center
#print axioms Jets.center

end ADM.SplitLimit
