import LatticeAtlasWindow
import LatticeCompatibilityFreeze

/-! # Uniqueness and overlap in the TT complement
The TT background may have infinitely many nonzero modes. Freeze all the
parameters before comparing the two correction balls. -/
noncomputable section
namespace ADM.Quantum.LatticeAtlas
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open LatticeChart
open scoped ContDiff
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {z : E → Q} {d : E → ℝ} {A B X Y : Mat E} {D M a : ℝ} {η : Relation E}

private theorem scalar_secant {q : Q} {U : Tensor R} (h : (g q).q = delta + U)
    (b : ℝ) (P V W : Tensor R) :
    scalarEq q b (P+V) - scalarEq q b (P+W) - pair delta (V-W) =
      pair U (V-W) - b • ((g q).w *
        (kin (g q).q (P+V) (V-W) + kin (g q).q (V-W) (P+W))) := by
  have e := scalar_step h b P W (V-W)
  rw [add_sub_cancel,add_right_comm (kin _ _ _),← kin_add_left,add_assoc P,
    add_sub_cancel] at e
  exact e

theorem Patch.secant (w : Patch z d B A M D)
    (hx : Regular η X (2*M)) (hy : Regular η Y (2*M)) (ha : Mcost (X-Y) a) :
    Source (system z d B X - system z d B Y - linear (X-Y)) (a/800) := by
  refine ⟨?_,?_,?_⟩
  · have e : (system z d B X - system z d B Y - linear (X-Y)).1 =
        fun s => pair (A s) ((X-Y) s) - d s • ((g (z s)).w *
          (kin (g (z s)).q ((B+X) s) ((X-Y) s) + kin (g (z s)).q ((X-Y) s) ((B+Y) s))) :=
      funext fun s => scalar_secant (w.metric s) _ _ _ _
    rw [e]
    have hk := (w.q.kin (w.data.add hx.cost) ha).add (w.q.kin ha (w.data.add hy.cost))
    refine ((w.control.cost.pair ha).sub (w.factor.times (f := d) (w.inv.mul hk))).mono ?_
    have h := mul_le_mul_of_nonneg_right w.rad.step ha.nonneg
    unfold variationRate at h
    linarith only [h, mul_nonneg (mul_nonneg w.factor.nonneg w.rad.pos.le) ha.nonneg]
  · intro j
    have e : (system z d B X - system z d B Y - linear (X-Y)).2 j =
        fun s => (-(1/2):ℝ) • LatticeExact.center (flux (A s) ((X-Y) s) j) := by
      funext s
      have h := vector_step (w.metric s) (B s) (Y s) ((hx.aligned.sub hy.aligned).comp s).sym j
      rw [Pi.sub_apply,add_sub_cancel] at h
      exact h
    rw [e]
    exact (w.control.project ha j).mono
      (by linarith only [mul_le_mul_of_nonneg_right w.rad.spatial ha.nonneg])
  · intro j s
    simpa only [add_sub_cancel] using source_centered z d B Y (X-Y) j s

/-- No relation between the Fourier presentations of the two solutions is required. -/
theorem Patch.injective (w : Patch z d B A M D)
    (hx : Regular η X (2*M)) (hy : Regular η Y (2*M))
    (e : system z d B X = system z d B Y) : X = Y := by
  have h : Mcost (X-Y) (2*M+2*M) := fun i j => (hx.cost i j).sub (hy.cost i j)
  refine sub_eq_zero.mp (h.eq_zero_of_halving ?_)
  intro r hr
  have hs := w.secant hx hy hr
  rw [e,sub_self,zero_sub] at hs
  have hl := hs.neg
  rw [neg_neg] at hl
  exact ((hx.aligned.sub hy.aligned).inverse_bound hl).mono (le_of_eq (by ring))

theorem Patch.freeze (w : Patch z d B A M D) (s : E) :
    Patch (fun _ : ℝ => z s) (fun _ => d s) (fun _ => B s) (fun _ => A s) M D :=
  ⟨w.rad,fun _ => w.metric s,
    ⟨w.control.cost.freeze s,fun k => (w.control.gradient k).freeze s⟩,
    fun _ => w.mom s,w.data.freeze s,w.factor.freeze s,w.inv.freeze s,w.cov.freeze s⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem freeze_solution (e : system z d B X = 0) (s : E) :
    system (fun _ : ℝ => z s) (fun _ => d s) (fun _ => B s) (fun _ => X s) = 0 :=
  Prod.ext (funext fun _ => congrFun (congrArg Prod.fst e) s)
    (funext fun i => funext fun _ => congrFun (congrFun (congrArg Prod.snd e) i) s)

variable {z' : F → Q} {d' : F → ℝ} {A' B' Y : Mat F} {D' M' : ℝ} {η' : Relation F}

/-- The larger of the two admissible balls contains both frozen solutions.
The two radii and factor bounds may come from unrelated certificates. -/
theorem Patch.compare (w : Patch z d B A M D) (w' : Patch z' d' B' A' M' D')
    (hx : Regular η X (2*M)) (hy : Regular η' Y (2*M'))
    (ex : system z d B X = 0) (ey : system z' d' B' Y = 0)
    {s : E} {t : F} (hz : z s = z' t) (hd : d s = d' t) (hb : B s = B' t) :
    X s = Y t := by
  have e := freeze_solution ex s
  have e' := freeze_solution ey t
  rcases le_total M' M with h | h
  · rw [← hz,← hd,← hb] at e'
    exact congrFun ((w.freeze s).injective (hx.freeze s) ((hy.freeze t).mono
      (by linarith)) (e.trans e'.symm)) 0
  · rw [hz,hd,hb] at e
    exact congrFun ((w'.freeze t).injective ((hx.freeze s).mono
      (by linarith)) (hy.freeze t) (e.trans e'.symm)) 0

#print axioms Patch.injective
#print axioms Patch.compare
end ADM.Quantum.LatticeAtlas
