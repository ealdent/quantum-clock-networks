import Undress

/- A solution times a weight that depends on the amplitudes of the waves is again
   nearly a solution. What leaks is the change of the kinetic energy. -/
namespace Weigh
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs Fixed Smooth Level Stands Slopes Undress
open scoped ContDiff

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {w : World n V} {f v ρ : ℝ → Shape n → V}

/-- A state times a weight. -/
noncomputable def put (g : Shape n → ℝ) (f : Shape n → V) (x : Shape n) : V := ((g x : ℝ) : ℂ) • f x

/-- What the weight does to the kinetic energy. -/
noncomputable def leak (g : Shape n → ℝ) (f : Shape n → V) (x : Shape n) : V :=
  ∑ j, ((2 : ℂ) • put (tilt g (axis j)) (dir (axis j) f) x + put (tilt (tilt g (axis j)) (axis j)) f x)

theorem tilt_top {g : Shape n → ℝ} (hg : ContDiff ℝ ∞ g) (e : Shape n) : ContDiff ℝ ∞ (tilt g e) := (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem real_one {g : Shape n → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ 1 g := hg.of_le (WithTop.coe_le_coe.mpr le_top)

theorem put_smooth {g : Shape n → ℝ} (hg : ContDiff ℝ ∞ g) {f : Shape n → V} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (put g f) :=
  (ContinuousLinearMap.lsmul ℝ ℂ (E := V)).isBoundedBilinearMap.contDiff.comp₂ (ofRealCLM.contDiff.comp hg) hf

theorem put_ok {g : Shape n → ℝ} (hg : ContDiff ℝ ∞ g) {f : Shape n → V} (o : Ok f) : Ok (put g f) :=
  ⟨put_smooth hg o.1, o.2.mono fun x hx => by rw [Function.mem_support] at hx ⊢; intro z; exact hx (by rw [put, z, smul_zero])⟩

theorem put_sm {g : Shape n → ℝ} (hg : ContDiff ℝ ∞ g) (h : Sm f) : Sm fun s => put g (f s) := (shape_fac hg).smul h

theorem dir_put {g : Shape n → ℝ} (hg : ContDiff ℝ 1 g) {f : Shape n → V} (hf : ContDiff ℝ 1 f) (e x : Shape n) : dir e (put g f) x = put g (dir e f) x + put (tilt g e) f x := by
  have hc : ContDiff ℝ 1 (put g f) := factor (m := 1) (ofRealCLM.contDiff.comp hg) hf
  have u := (along hc e x).unique ((along hg e x).ofReal_comp.smul (along hf e x))
  simp only [zero_smul, add_zero] at u
  exact u

theorem kin_put {g : Shape n → ℝ} (hg : ContDiff ℝ ∞ g) {f : Shape n → V} (hf : ContDiff ℝ ∞ f) (x : Shape n) : kin (put g f) x = put g (kin f) x - leak g f x := by
  have d2 : ∀ e : Shape n, dir e (dir e (put g f)) x = put g (dir e (dir e f)) x + ((2 : ℂ) • put (tilt g e) (dir e f) x + put (tilt (tilt g e) e) f x) := fun e => by
    have h1 : dir e (put g f) = fun x => put g (dir e f) x + put (tilt g e) f x := funext fun x => dir_put (real_one hg) (one_of hf) e x
    have hd := dir_smooth_top hf e
    have ht := tilt_top hg e
    rw [h1, dir_add (one_of (put_smooth hg hd)) (one_of (put_smooth ht hf)), dir_put (real_one hg) (one_of hd), dir_put (real_one ht) (one_of hf)]
    module
  have k : put g (kin f) x = -∑ j, put g (dir (axis j) (dir (axis j) f)) x := by
    show ((g x : ℝ) : ℂ) • kin f x = _
    rw [kin, smul_neg, Finset.smul_sum]; rfl
  rw [k, kin, leak]
  simp only [d2]
  rw [Finset.sum_add_distrib]; abel

theorem leak_smooth {g : Shape n → ℝ} (hg : ContDiff ℝ ∞ g) (h : Sm f) : Sm fun s => leak g (f s) :=
  ContDiffOn.sum fun j _ => ((put_sm (tilt_top hg _) (h.dir (axis j))).const_smul (2 : ℂ)).add (put_sm (tilt_top (tilt_top hg _) _) h)

/-- The same universe with another energy of the shape. -/
noncomputable def other (w : World n V) {U : Shape n → ℝ} {low : ℝ} (low0 : 0 ≤ low) (smooth : ContDiff ℝ 2 U) (above : ∀ x, -low ≤ U x) : World n V :=
  { w with U := U, low := low, low0 := low0, smooth := smooth, above := above }

/-- What disturbs a solution with the weight g. -/
noncomputable def leaked (w : World n V) (g : Shape n → ℝ) (f ρ : ℝ → Shape n → V) (s : ℝ) (x : Shape n) : V := put g (ρ s) x + ((w.b₁ s : ℝ) : ℂ) • leak g (f s) x

/-- **A solution with a weight is nearly a solution**, also for another energy of
    the shape that is the same where the weight is not zero. -/
theorem weighed {U : Shape n → ℝ} {low : ℝ} {low0 : 0 ≤ low} {smooth : ContDiff ℝ 2 U} {above : ∀ x, -low ≤ U x} (hU : ContDiff ℝ ∞ w.U) (a : w.Runs f v ρ) (hf : Sm f)
    {g : Shape n → ℝ} (hg : ContDiff ℝ ∞ g) (same : ∀ x, g x ≠ 0 → U x = w.U x) :
    (other w low0 smooth above).Runs (fun s => put g (f s)) (fun s => put g (v s)) (leaked w g f ρ) := by
  obtain ⟨hv, hρ⟩ := all_smooth hU a hf
  have nf : Near f := fun A B h => (a.near A B h).imp fun _ c => ⟨c.1, fun s hs x hx => (c.2 s hs x hx).1⟩
  have nv : Near v := fun A B h => (a.near A B h).imp fun _ c => ⟨c.1, fun s hs x hx => (c.2 s hs x hx).2.2.1⟩
  have nρ : Near ρ := fun A B h => (a.near A B h).imp fun _ c => ⟨c.1, fun s hs x hx => (c.2 s hs x hx).2.2.2⟩
  have z : ∀ {h : ℝ → Shape n → V} {g : Shape n → ℝ}, Near h → Near fun s => put g (h s) := fun h => h.of fun s x z => by rw [put, z, smul_zero]
  have nl : Near fun s => leak g (f s) := fun A B h => by
    obtain ⟨K, hK, zf⟩ := nf A B h
    refine ⟨K, hK, fun s hs x hx => Finset.sum_eq_zero fun j _ => ?_⟩
    have o : (f s) =ᶠ[𝓝 x] fun _ => 0 := by filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using zf s hs y hy
    have d : dir (axis j) (f s) x = 0 := by show fderiv ℝ (f s) x _ = 0; rw [o.fderiv_eq]; simp
    rw [put, put, d, zf s hs x hx, smul_zero, smul_zero, smul_zero, add_zero]
  have sf := put_sm hg hf
  have sl : Sm (leaked w g f ρ) := (put_sm hg hρ).add ((size_fac (n := n) (pow_fac (w.c / w.k ^ 2) (-2 * w.q - 2))).smul (leak_smooth hg hf))
  refine ⟨fun s h => sf.two h, sf.cont, sf.kin.cont, (put_sm hg hv).cont, sl.cont, fun A B h => ?_, fun s h x => ?_, fun s h x => ?_⟩
  · obtain ⟨C₁, h1, z1⟩ := (z nf : Near fun s => put g (f s)) A B h
    obtain ⟨C₂, h2, z2⟩ := (z nf : Near fun s => put g (f s)).kin A B h
    obtain ⟨C₃, h3, z3⟩ := (z nv : Near fun s => put g (v s)) A B h
    obtain ⟨C₄, h4, z4⟩ := (z nρ : Near fun s => put g (ρ s)) A B h
    obtain ⟨C₅, h5, z5⟩ := nl A B h
    refine ⟨C₁ ∪ C₂ ∪ C₃ ∪ C₄ ∪ C₅, (((h1.union h2).union h3).union h4).union h5, fun s hs x hx => ?_⟩
    simp only [Set.mem_union, not_or] at hx
    obtain ⟨⟨⟨⟨x1, x2⟩, x3⟩, x4⟩, x5⟩ := hx
    refine ⟨z1 s hs x x1, z2 s hs x x2, z3 s hs x x3, ?_⟩
    have k1 := z4 s hs x x4; have k2 := z5 s hs x x5
    simp only [leaked] at k1 k2 ⊢; rw [k1, k2, smul_zero, add_zero]
  · refine ((a.df s h x).const_smul ((g x : ℝ) : ℂ)).congr_deriv ?_
    show ((g x : ℝ) : ℂ) • ((w.pace s : ℝ) : ℂ) • v s x = ((w.pace s : ℝ) : ℂ) • put g (v s) x
    rw [put, smul_comm]
  · refine ((a.dv s h x).const_smul ((g x : ℝ) : ℂ)).congr_deriv ?_
    have e : ((U x : ℝ) : ℂ) • put g (f s) x = ((w.U x : ℝ) : ℂ) • put g (f s) x := by
      by_cases gx : g x = 0
      · rw [put, gx, ofReal_zero, zero_smul, smul_zero, smul_zero]
      · rw [same x gx]
    have p : (other w low0 smooth above).push (fun s => put g (f s)) s x = ((w.b₁ s : ℝ) : ℂ) • kin (put g (f s)) x + ((w.b₂ s : ℝ) : ℂ) • (((U x : ℝ) : ℂ) • put g (f s) x) + ((w.b₃ s : ℝ) : ℂ) • w.H (put g (f s) x) := by
      show ((w.b₁ s : ℝ) : ℂ) • kin (put g (f s)) x + ((w.b₂ s * U x : ℝ) : ℂ) • put g (f s) x + ((w.b₃ s : ℝ) : ℂ) • w.H (put g (f s) x) = _
      push_cast; module
    show _ = -(((w.pace s : ℝ) : ℂ) • (put g (f s) x + (other w low0 smooth above).push (fun s => put g (f s)) s x + leaked w g f ρ s x))
    rw [p, e, kin_put hg (hf.slice h), leaked]
    simp only [World.push, put, map_smul]; push_cast; module

/-! ## Weights that grow with the amplitudes -/

/-- The weight exp (e·x). -/
noncomputable def expo (e x : Shape n) : ℝ := Real.exp (inner ℝ e x)

theorem expo_smooth (e : Shape n) : ContDiff ℝ ∞ (expo e) := (contDiff_const.inner ℝ contDiff_id).exp

theorem expo_tilt (e a x : Shape n) : tilt (expo e) a x = inner ℝ e a * expo e x := by
  have d := along (real_one (expo_smooth e)) a x
  have k : HasDerivAt (fun t : ℝ => expo e (x + t • a)) (expo e x * inner ℝ e a) 0 := by
    have l : HasDerivAt (fun t : ℝ => inner ℝ e (x + t • a)) (inner ℝ e a) 0 := by
      have : (fun t : ℝ => inner ℝ e (x + t • a)) = fun t => inner ℝ e x + t * inner ℝ e a := funext fun t => by rw [inner_add_right, inner_smul_right]
      rw [this]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ e a)).const_add (inner ℝ e x)
    simpa [expo] using l.exp
  rw [mul_comm]; exact d.unique k

theorem parts_of (e : Shape n) : e = ∑ j, e j • axis j := by
  ext i
  show e i = (EuclideanSpace.proj i : Shape n →L[ℝ] ℝ) (∑ j, e j • axis j)
  rw [map_sum]
  simp [axis, EuclideanSpace.single_apply]

theorem dir_parts (f : Shape n → V) (e x : Shape n) : dir e f x = ∑ j, ((e j : ℝ) : ℂ) • dir (axis j) f x := by
  show fderiv ℝ f x e = _
  conv_lhs => rw [parts_of e, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; exact (coe_smul (e j) _).symm

theorem inner_axis (e : Shape n) (j : Fin n) : inner ℝ e (axis j) = e j := by
  rw [axis, EuclideanSpace.inner_single_right]; simp

theorem sq_parts (e : Shape n) : ∑ j, e j ^ 2 = ‖e‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]

/-- What leaks from such a weight: twice the slope along e, less a constant. -/
theorem expo_leak (e : Shape n) {f : Shape n → V} (hf : ContDiff ℝ ∞ f) (x : Shape n) :
    leak (expo e) f x = (2 : ℂ) • dir e (put (expo e) f) x - ((‖e‖ ^ 2 : ℝ) : ℂ) • put (expo e) f x := by
  have t2 : ∀ a, tilt (tilt (expo e) a) a x = inner ℝ e a ^ 2 * expo e x := fun a => by
    have : tilt (expo e) a = fun x => inner ℝ e a * expo e x := funext fun x => expo_tilt e a x
    rw [this]
    have d := along ((real_one (expo_smooth e)).const_smul (inner ℝ e a)) a x
    have k := (along (real_one (expo_smooth e)) a x).const_mul (inner ℝ e a)
    have u := d.unique k
    change tilt (fun x => inner ℝ e a * expo e x) a x = inner ℝ e a * tilt (expo e) a x at u
    rw [u, expo_tilt]; ring
  have s1 : dir e (put (expo e) f) x = put (expo e) (dir e f) x + ((‖e‖ ^ 2 : ℝ) : ℂ) • put (expo e) f x := by
    rw [dir_put (real_one (expo_smooth e)) (one_of hf)]
    congr 1
    rw [put, expo_tilt, real_inner_self_eq_norm_sq, put, smul_smul]; push_cast; rfl
  have s2 : ∑ j, put (tilt (tilt (expo e) (axis j)) (axis j)) f x = ((‖e‖ ^ 2 : ℝ) : ℂ) • put (expo e) f x := by
    rw [← sq_parts, ofReal_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [put, t2, inner_axis, put, smul_smul]; push_cast; rfl
  have s3 : ∑ j, (2 : ℂ) • put (tilt (expo e) (axis j)) (dir (axis j) f) x = (2 : ℂ) • put (expo e) (dir e f) x := by
    have : put (expo e) (dir e f) x = ∑ j, put (tilt (expo e) (axis j)) (dir (axis j) f) x := by
      show ((expo e x : ℝ) : ℂ) • dir e f x = _
      rw [dir_parts f e, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      show _ = ((tilt (expo e) (axis j) x : ℝ) : ℂ) • dir (axis j) f x
      rw [expo_tilt, inner_axis, smul_smul]; congr 1; push_cast; ring
    rw [this, Finset.smul_sum]
  rw [leak, Finset.sum_add_distrib, s2, s3, s1]; module

/-- The slope along e is not larger than the kinetic energy allows. -/
theorem dir_le_kin (e : Shape n) {f : Shape n → V} (o : Ok f) : ‖pack (dir e f)‖ ^ 2 ≤ ‖e‖ ^ 2 * (inner ℂ (pack f) (pack (kin f))).re := by
  have k := kin_with (top_two o.1) o.2 (top_two o.1) o.2
  have r : (inner ℂ (pack f) (pack (kin f))).re = ∑ j, ‖pack (dir (axis j) f)‖ ^ 2 := by
    rw [k, re_sum]; exact Finset.sum_congr rfl fun j _ => inner_self_eq_norm_sq (𝕜 := ℂ) _
  have s : ∀ (t : Finset (Fin n)) (F : Fin n → States n V) (x : Shape n), (∑ j ∈ t, F j) x = ∑ j ∈ t, F j x := fun t F x => by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t h ih => rw [Finset.sum_insert h, Finset.sum_insert h, add_at, ih]
  have e1 : pack (dir e f) = ∑ j, ((e j : ℝ) : ℂ) • pack (dir (axis j) f) := by
    ext x; rw [(o.dir e).at_, s, dir_parts]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_at, (o.dir _).at_]
  have n1 : ‖pack (dir e f)‖ ≤ ∑ j, |e j| * ‖pack (dir (axis j) f)‖ := by
    rw [e1]; exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => by rw [norm_smul, norm_real, Real.norm_eq_abs]))
  have n2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |e j|) fun j => ‖pack (dir (axis j) f)‖
  rw [r, ← sq_parts]
  simp only [sq_abs] at n2
  exact (pow_le_pow_left₀ (norm_nonneg _) n1 2).trans n2

#print axioms kin_put
#print axioms weighed
#print axioms expo_leak
#print axioms dir_le_kin
end Weigh
