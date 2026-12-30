import LatticeLiftMean
import HJTensorGeometry

/-! # An algebra of actual metric functions near the flat torus

Every generator is a globally defined curve of smooth periodic functions.
The configuration line uses the region convention away from zero.
Only equality on a neighbourhood of zero is needed. -/
noncomputable section
namespace ADM.Quantum.LatticeLift
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1900000

def path (h : Tensor R) (t : ℝ) : Q := region.move (flat 0) (pack (h,0)) t

@[simp] theorem path_start (h : Tensor R) : path h 0 = flat 0 := region.start _ _

theorem path_q {h : Tensor R} (hs : Sym h) :
    ∀ᶠ t : ℝ in 𝓝 0, (g (path h t)).q = delta + t • h := by
  filter_upwards [move_line (flat 0) (h,0) hs] with t ht
  funext i j
  exact congrFun ht (some (i,j))

def vol (h : Tensor R) (t : ℝ) := (g (path h t)).v
def inv (h : Tensor R) (t : ℝ) := (g (path h t)).w

theorem vol_pos (h : Tensor R) (t : ℝ) (x : Point) : 0 < eval x (vol h t) :=
  g_positive (path h t) x

def aux (h : Tensor R) (t : ℝ) : R := reciprocal (1 + vol h t) (fun x => by
  rw [map_add,map_one]
  exact (add_pos one_pos (vol_pos h t x)).ne')

theorem vol_inv (h : Tensor R) (t : ℝ) : vol h t * inv h t = 1 := (g (path h t)).volume
theorem vol_aux (h : Tensor R) (t : ℝ) : (1 + vol h t) * aux h t = 1 := mul_reciprocal _ _

@[simp] theorem vol_base (h : Tensor R) : vol h 0 = 1 := by rw [vol,path_start,HJ.origin_volume]
@[simp] theorem inv_base (h : Tensor R) : inv h 0 = 1 := by
  simpa only [vol_base,one_mul] using vol_inv h 0
@[simp] theorem aux_base (h : Tensor R) : aux h 0 = half R := by
  apply eval_ext
  intro x
  rw [aux,reciprocal_eval,vol_base,map_add,map_one,show eval x (half R) = 1/2 from rfl]
  norm_num

/-- The auxiliary inverse rationalizes differences of square roots. -/
inductive Taylor (h : Tensor R) : (ℝ → R) → Prop
  | fixed {a : R} (ha : Trig a) : Taylor h (fun _ => a)
  | param : Taylor h (fun t => t • (1:R))
  | volume : Taylor h (vol h)
  | inverse : Taylor h (inv h)
  | auxiliary : Taylor h (aux h)
  | add {F G : ℝ → R} (hf : Taylor h F) (hg : Taylor h G) : Taylor h (fun t => F t + G t)
  | mul {F G : ℝ → R} (hf : Taylor h F) (hg : Taylor h G) : Taylor h (fun t => F t * G t)
  | congr {F G : ℝ → R} (hf : Taylor h F) (he : F =ᶠ[𝓝 0] G) : Taylor h G

variable {h : Tensor R} {F G : ℝ → R}

theorem Taylor.trig (hf : Taylor h F) : Trig (F 0) := by
  induction hf with
  | fixed ha => exact ha
  | param => simpa only [zero_smul] using Trig.zero
  | volume => rw [vol_base]; exact Trig.one
  | inverse => rw [inv_base]; exact Trig.one
  | auxiliary => rw [aux_base]; exact Trig.half_const
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg
  | congr _ he hi => rw [← he.self_of_nhds]; exact hi

theorem Taylor.scale (hf : Taylor h F) (c : ℝ) : Taylor h (fun t => c • F t) :=
  (Taylor.fixed (Trig.constant c) |>.mul hf).congr (Eventually.of_forall fun t => by
    change algebraMap ℝ R c * F t = c • F t
    rw [Algebra.smul_def])

theorem Taylor.neg (hf : Taylor h F) : Taylor h (fun t => -F t) := by
  simpa only [neg_one_smul] using hf.scale (-1)

theorem Taylor.sub (hf : Taylor h F) (hg : Taylor h G) : Taylor h (fun t => F t - G t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Taylor.param_mul (hf : Taylor h F) (n : ℕ) : Taylor h (fun t => t^n • F t) := by
  induction n with
  | zero => simpa only [pow_zero,one_smul] using hf
  | succ n ih =>
    refine (Taylor.param.mul ih).congr (Eventually.of_forall fun t => ?_)
    simp only [smul_mul_assoc,one_mul,smul_smul,pow_succ']

theorem Taylor.sum {ι : Type} (s : Finset ι) {A : ι → ℝ → R}
    (ha : ∀ i ∈ s, Taylor h (A i)) : Taylor h (fun t => ∑ i ∈ s, A i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Taylor.fixed (h := h) Trig.zero)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i (Finset.mem_insert_self _ _)).add (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

theorem Taylor.all {A : ℝ → I → R} (ha : ∀ i, Taylor h (fun t => A t i)) :
    Taylor h (fun t => ∑ i, A t i) := Taylor.sum _ (A := fun i t => A t i) (fun i _ => ha i)

theorem vol_joint (h : Tensor R) (x : Point) :
    ContinuousAt (fun y : ℝ × Point => eval y.2 (vol h y.1)) (0,x) := by
  simpa only [vol,path,read_v] using (region.jet (flat 0) metric.v (pack (h,0))).base.joint x

theorem Taylor.joint (hf : Taylor h F) (x : Point) :
    ContinuousAt (fun y : ℝ × Point => eval y.2 (F y.1)) (0,x) := by
  induction hf with
  | fixed ha => exact Variation.fixed _ _
  | param => simp only [map_smul,smul_eq_mul,map_one,mul_one]; exact continuousAt_fst
  | volume => exact vol_joint _ _
  | inverse =>
    simpa only [inv,path,read_w] using (region.jet (flat 0) metric.w (pack (h,0))).base.joint x
  | auxiliary =>
    simp only [aux,reciprocal_eval,map_add,map_one]
    exact (continuousAt_const.add (vol_joint h x)).inv₀ (add_pos one_pos (vol_pos h 0 x)).ne'
  | add _ _ hf hg => simp only [map_add]; exact hf.add hg
  | mul _ _ hf hg => simp only [map_mul]; exact hf.mul hg
  | congr _ he hi =>
    refine hi.congr ?_
    filter_upwards [continuousAt_fst.tendsto.eventually he] with y hy
    rw [hy]

#print axioms Taylor.joint
#print axioms Taylor.trig
end ADM.Quantum.LatticeLift
