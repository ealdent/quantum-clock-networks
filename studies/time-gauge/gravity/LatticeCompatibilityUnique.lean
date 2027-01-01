import LatticeChartSolve

/-! # Injectivity of the projected nonlinear equations on a Fourier ball

The endpoints of a secant can be up to twice the radius apart. Factoring
the kinetic difference against the two endpoints keeps the same contraction
constant without a smallness assumption on the difference.
-/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open scoped Topology
open LatticeLift
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

theorem Window.secant (w : Window z d B A M D)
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

/-- The right inverse estimate also controls any preassigned solution in the
TT complement, by uniqueness of a tensor there with given trace and divergence. -/
theorem Aligned.inverse_bound (hx : Aligned η X) (ha : Source (linear X) a) :
    Mcost X (400*a) := by
  obtain ⟨Z,hz,e⟩ := free_inverse geometry ha
  have h : Z = X := by
    funext s
    have ht : pair delta (Z s) = translate 0 (pair delta (X s)) := by
      rw [translate_zero]
      exact congrFun (congrArg Prod.fst e) s
    have hd (j : I) : divT chart (Z s) j = translate 0 (divT chart (X s) j) := by
      rw [translate_zero]
      exact congrFun (congrFun (congrArg Prod.snd e) j) s
    rw [cut_unique (hx.comp s).cut (hz.aligned.comp s).cut
      (hx.comp s).sym (hz.aligned.comp s).sym ht hd]
    funext i j
    exact translate_zero _
  rw [← h]
  exact hz.cost

theorem Mcost.eq_zero_of_halving (h : Mcost X a)
    (step : ∀ {r : ℝ}, Mcost X r → Mcost X (r/2)) : X = 0 := by
  have bound (n : ℕ) : Mcost X (a*(1/2:ℝ)^n) := by
    induction n with
    | zero => simpa using h
    | succ n ih => rw [pow_succ,← mul_assoc,mul_one_div]; exact step ih
  have lim : Tendsto (fun n : ℕ => a*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul a
  funext s i j
  apply eval_ext
  intro x
  rw [Pi.zero_apply,Pi.zero_apply,Pi.zero_apply,map_zero]
  refine tiny_zero fun ε hε => ?_
  obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  exact ((bound n i j).eval s x).trans hn.le

/-- No relation between the Fourier presentations of the two solutions is required. -/
theorem Window.injective (w : Window z d B A M D)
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

#print axioms Window.secant
#print axioms Aligned.inverse_bound
#print axioms Window.injective
end ADM.Quantum.LatticeChart
