import Fieldrules
import Onedipole
import Forcestates
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/- **The true states of light and matter obey the rules.** `States` is the space of the states in which every power of the number of quanta has a finite mean, with the overlap as the inner product. On it one can put in and take out quanta without an end, and `rules` shows that this fulfils the list in `Fieldrules`. `full` says for matter with finitely many levels: if no state is left alone both by the energy `h` and by the quantity `d`, then `d` with finitely many powers of `h` does at least a fixed amount to every state. -/
namespace Tamerules
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap Filter Topology
open Waveclocks (energy)
open Asklight (acts total le_total)
open Pairsums Lightforce Fieldrules
open Onedipole (Apart)

section space
variable (κ W : Type*) [Fintype κ] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The states in which every power of the number of quanta has a finite mean. -/
def tame : Submodule ℂ ((κ →₀ ℕ) → W) where
  carrier := {Φ | Tame Φ}
  add_mem' := fun h h' => Tame.add h h'
  zero_mem' := tame_zero
  smul_mem' := fun c _ h => Tame.smul h c

/-- These states as a space of their own. -/
def States : Type _ := tame κ W

noncomputable instance : AddCommGroup (States κ W) := inferInstanceAs (AddCommGroup (tame κ W))
noncomputable instance : Module ℂ (States κ W) := inferInstanceAs (Module ℂ (tame κ W))

variable {κ W}

/-- The parts of the state for each pattern of quanta. -/
def States.parts (u : States κ W) : (κ →₀ ℕ) → W := u.1
theorem States.good (u : States κ W) : Tame u.parts := u.2
def make (Φ : (κ →₀ ℕ) → W) (h : Tame Φ) : States κ W := ⟨Φ, h⟩
theorem States.same {u v : States κ W} (h : u.parts = v.parts) : u = v := Subtype.ext h

theorem parts_add (u v : States κ W) : (u + v).parts = u.parts + v.parts := rfl
theorem parts_smul (c : ℂ) (u : States κ W) : (c • u).parts = c • u.parts := rfl

omit [InnerProductSpace ℂ W] in
theorem none_long {u : (κ →₀ ℕ) → W} (h : Tame u) (z : len u ^ 2 = 0) : u = 0 := funext fun n => by
  rw [len_sq] at z
  have k := (h.sq.hasSum_iff.mpr z)
  have e := (hasSum_zero_iff_of_nonneg fun n => sq_nonneg _).mp k
  have := congrFun e n
  simpa using this

noncomputable def core : InnerProductSpace.Core ℂ (States κ W) where
  inner u v := pair u.parts v.parts
  conj_inner_symm u v := pair_conj _ _
  re_inner_nonneg u := by
    show 0 ≤ RCLike.re (pair u.parts u.parts)
    rw [pair_self]
    exact (sq_nonneg (len u.parts)).trans_eq (Complex.ofReal_re _).symm
  add_left u v w := pair_add' w.good u.good v.good
  smul_left u v c := pair_smul' _ _ _
  definite u h := States.same (none_long u.good (by
    have k : pair u.parts u.parts = 0 := h
    rw [pair_self] at k
    exact_mod_cast k))

noncomputable instance : NormedAddCommGroup (States κ W) := core.toNormedAddCommGroup
noncomputable instance : InnerProductSpace ℂ (States κ W) := InnerProductSpace.ofCore core

theorem overlap (u v : States κ W) : ⟪u, v⟫_ℂ = pair u.parts v.parts := rfl

theorem size (u : States κ W) : ‖u‖ = len u.parts := by
  have k : ((‖u‖ ^ 2 : ℝ) : ℂ) = ((len u.parts ^ 2 : ℝ) : ℂ) := by
    rw [← pair_self, ← overlap, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have k' : ‖u‖ ^ 2 = len u.parts ^ 2 := by exact_mod_cast k
  exact (pow_left_inj₀ (norm_nonneg _) (len_nonneg _) two_ne_zero).mp k'

theorem energy_abs (f : κ → ℝ) (n : κ →₀ ℕ) : |energy f n| ≤ (∑ k, |f k|) * ((total n + 1 : ℕ) : ℝ) := by
  rw [energy, Finsupp.sum_fintype _ _ (by simp), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, Nat.abs_cast, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (le_total n k).trans (Nat.le_succ _)) (abs_nonneg _)

theorem weighed (f : κ → ℝ) {Φ : (κ →₀ ℕ) → W} (h : Tame Φ) : Tame fun n => (energy f n : ℂ) • Φ n := fun p => by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) ((h (p + 2)).mul_left ((∑ k, |f k|) ^ 2))
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  have a := pow_le_pow_left₀ (abs_nonneg _) (energy_abs f n) 2
  have b := mul_le_mul_of_nonneg_right a (sq_nonneg ‖Φ n‖)
  have c := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ ((total n + 1 : ℕ) : ℝ) ^ p)
  refine c.trans_eq ?_
  rw [mul_pow, pow_add]
  ring

end space

section rules
variable {κ W : Type*} [Fintype κ] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

variable (W) in
noncomputable def takes (k : κ) : States κ W →ₗ[ℂ] States κ W where
  toFun u := make (down k u.parts) (u.good.down k)
  map_add' _ _ := States.same (map_add (down k) _ _)
  map_smul' _ _ := States.same (map_smul (down k) _ _)

variable (W) in
noncomputable def gives (k : κ) : States κ W →ₗ[ℂ] States κ W where
  toFun u := make (up k u.parts) (u.good.up k)
  map_add' _ _ := States.same (map_add (up k) _ _)
  map_smul' _ _ := States.same (map_smul (up k) _ _)

variable (W) in
noncomputable def matter (B : W →L[ℂ] W) : States κ W →ₗ[ℂ] States κ W where
  toFun u := make (on B u.parts) (u.good.on B)
  map_add' _ _ := States.same (map_add (on B) _ _)
  map_smul' _ _ := States.same (map_smul (on B) _ _)

variable (W) in
noncomputable def counts (f : κ → ℝ) : States κ W →ₗ[ℂ] States κ W where
  toFun u := make (fun n => (energy f n : ℂ) • u.parts n) (weighed f u.good)
  map_add' _ _ := States.same (funext fun _ => smul_add _ _ _)
  map_smul' _ _ := States.same (funext fun _ => smul_comm _ _ _)

theorem takes_move (k : κ) (u v : States κ W) : ⟪gives W k u, v⟫_ℂ = ⟪u, takes W k v⟫_ℂ := pair_move k _ _
theorem takes_move' (k : κ) (u v : States κ W) : ⟪takes W k u, v⟫_ℂ = ⟪u, gives W k v⟫_ℂ := (pair_move' k _ _).symm
theorem counts_sym (f : κ → ℝ) (u v : States κ W) : ⟪counts W f u, v⟫_ℂ = ⟪u, counts W f v⟫_ℂ := tsum_congr fun n => by
  show ⟪(energy f n : ℂ) • u.parts n, v.parts n⟫_ℂ = ⟪u.parts n, (energy f n : ℂ) • v.parts n⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]

theorem takes_two (k l : κ) (v : States κ W) : takes W k (takes W l v) = takes W l (takes W k v) := States.same (down_down k l _)

theorem counts_takes (f : κ → ℝ) (k : κ) (v : States κ W) : counts W f (takes W k v) = takes W k (counts W f v) - (f k : ℂ) • takes W k v := States.same <| funext fun n => by
  show (energy f n : ℂ) • ((√(n k + 1 : ℕ) : ℂ) • v.parts (n + Finsupp.single k 1)) = (√(n k + 1 : ℕ) : ℂ) • ((energy f (n + Finsupp.single k 1) : ℂ) • v.parts (n + Finsupp.single k 1)) - (f k : ℂ) • ((√(n k + 1 : ℕ) : ℂ) • v.parts (n + Finsupp.single k 1))
  rw [energy_more]
  push_cast
  module

variable [DecidableEq κ] [CompleteSpace W]

/-- **The rules hold for the true states of light and matter.** -/
noncomputable def rules : Rules κ W (States κ W) where
  out := takes W
  into := gives W
  on := matter W
  count := counts W
  move := takes_move
  out_out := takes_two
  into_into k l v := ext_inner_right ℂ fun u => by rw [takes_move, takes_move, takes_move, takes_move, takes_two]
  out_into k l v := States.same (by
    refine (down_up k l v.parts).trans ?_
    by_cases h : k = l
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]; rfl)
  on_add A B v := States.same (funext fun _ => rfl)
  on_sub A B v := States.same (funext fun _ => rfl)
  on_mul A B v := rfl
  on_star B u v := pair_on B _ _
  on_le B v := by rw [size, size]; exact len_on v.good B
  on_out B k v := States.same (down_on B k _).symm
  on_into B k v := States.same (up_on B k _).symm
  count_out := counts_takes
  count_into f k v := ext_inner_right ℂ fun u => by
    rw [counts_sym, takes_move, inner_add_left, takes_move, counts_sym, inner_smul_left, takes_move, Complex.conj_ofReal, ← inner_smul_right, ← inner_add_right]
    congr 1
    rw [counts_takes]
    abel
  count_on f B v := States.same (funext fun _ => (map_smul B _ _).symm)
  count_count f g v := States.same (funext fun _ => smul_comm _ _ _)
  count_sym := counts_sym

/-- The equation without time says that the whole energy takes the state to zero. -/
theorem solved {f r : κ → ℝ} {h d : W →L[ℂ] W} (sym : adjoint d = d) {E : ℝ} {Φ : (κ →₀ ℕ) → W} (t : Tame Φ) (plain : ∀ n, ((E - energy f n : ℝ) : ℂ) • Φ n - h (Φ n) = acts (fun k => (r k : ℂ) • d) Φ n) : whole rules f h d r E (make Φ t) = 0 := States.same <| funext fun n => by
  have w : (matter W d (wave rules r r (make Φ t))).parts = acts (fun k => (r k : ℂ) • d) Φ := by
    have parts_sum : ∀ (s : Finset κ) (F : κ → States κ W), (∑ k ∈ s, F k).parts = ∑ k ∈ s, (F k).parts := fun s F => by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, parts_add, ih]
    rw [wave_at, map_sum, parts_sum, acts_parts]
    refine Finset.sum_congr rfl fun k _ => funext fun n => ?_
    have a : adjoint ((r k : ℂ) • d) = (r k : ℂ) • d := by rw [LinearIsometryEquiv.map_smulₛₗ, sym, Complex.conj_ofReal]
    rw [a]
    show d ((r k : ℂ) • (√(n k + 1 : ℕ) : ℂ) • Φ (n + Finsupp.single k 1) + (r k : ℂ) • (√(n k) : ℂ) • Φ (n - Finsupp.single k 1)) = (√(n k) : ℂ) • (r k : ℂ) • d (Φ (n - Finsupp.single k 1)) + (√(n k + 1 : ℕ) : ℂ) • (r k : ℂ) • d (Φ (n + Finsupp.single k 1))
    simp only [map_add, map_smul]
    module
  have p := plain n
  rw [← w] at p
  show (energy f n : ℂ) • Φ n + h (Φ n) + (matter W d (wave rules r r (make Φ t))).parts n - (E : ℂ) • Φ n = 0
  rw [← p]
  push_cast
  module

end rules

section levels
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- If `d` did nothing to all powers of `h` on a state, there would be a state that both leave alone. -/
theorem some_power {h d : W →L[ℂ] W} (apart : Apart h d) {w : W} (w0 : w ≠ 0) : ∃ i : ℕ, d ((h ^ i) w) ≠ 0 := by
  by_contra no
  push_neg at no
  let S : Submodule ℂ W := ⨅ i : ℕ, LinearMap.ker ((d * h ^ i : W →L[ℂ] W) : W →ₗ[ℂ] W)
  have inS : ∀ x, x ∈ S ↔ ∀ i : ℕ, d ((h ^ i) x) = 0 := fun x => by simp [S, Submodule.mem_iInf]
  have keep : ∀ x ∈ S, (h : W →ₗ[ℂ] W) x ∈ S := fun x hx => (inS _).mpr fun i => by
    have := (inS x).mp hx (i + 1)
    rwa [pow_succ] at this
  haveI : Nontrivial S := ⟨⟨⟨w, (inS w).mpr no⟩, 0, fun e => w0 (congrArg Subtype.val e)⟩⟩
  obtain ⟨μ, hμ⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (show Module.End ℂ S from (h : W →ₗ[ℂ] W).restrict keep)
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have x0 : (x : W) ≠ 0 := fun e => hx.2 (Subtype.ext e)
  have hx' : h x = μ • (x : W) := congrArg Subtype.val hx.apply_eq_smul
  have dx : d x = 0 := by simpa using (inS x).mp x.2 0
  refine apart ((‖(x : W)‖⁻¹ : ℂ) • (x : W)) ?_ ⟨μ, ?_⟩ ⟨0, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr x0)]
  · rw [map_smul, hx', smul_comm]
  · rw [map_smul, dx, smul_zero, zero_smul]

/-- **Finitely many powers are enough**, with a fixed number for all states of the matter. -/
theorem full_levels {h d : W →L[ℂ] W} (apart : Apart h d) : ∃ (a : ℝ) (N : ℕ), 0 < a ∧ ∀ w, a * ‖w‖ ≤ ∑ i ∈ Finset.range N, ‖(d * h ^ i) w‖ := by
  let g : ℕ → W → ℝ := fun N w => ∑ i ∈ Finset.range N, ‖(d * h ^ i) w‖
  have gc : ∀ N, Continuous (g N) := fun N => continuous_finset_sum _ fun i _ => (d * h ^ i).continuous.norm
  have grows : ∀ w, Monotone fun N => g N w := fun w N M le => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono le) fun _ _ _ => norm_nonneg _
  haveI : ProperSpace W := FiniteDimensional.proper ℂ W
  have cpt : IsCompact (Metric.sphere (0 : W) 1) := isCompact_sphere _ _
  obtain ⟨N, cover⟩ := cpt.elim_directed_cover (fun N => {w | 0 < g N w}) (fun N => isOpen_lt continuous_const (gc N)) (fun w hw => by
    have w0 : w ≠ 0 := fun e => by rw [e] at hw; simp at hw
    obtain ⟨i, hi⟩ := some_power apart w0
    refine Set.mem_iUnion.mpr ⟨i + 1, ?_⟩
    exact (norm_pos_iff.mpr hi).trans_le (Finset.single_le_sum (f := fun i => ‖(d * h ^ i) w‖) (fun _ _ => norm_nonneg _) (Finset.self_mem_range_succ i))) (directed_of_isDirected_le fun N M le w (hw : 0 < g N w) => hw.trans_le (grows w le))
  have low : ∃ a, 0 < a ∧ ∀ w ∈ Metric.sphere (0 : W) 1, a ≤ g N w := by
    by_cases ne : (Metric.sphere (0 : W) 1).Nonempty
    · obtain ⟨w, hw, least⟩ := cpt.exists_isMinOn ne (gc N).continuousOn
      exact ⟨g N w, cover hw, fun v hv => least hv⟩
    · exact ⟨1, one_pos, fun w hw => absurd ⟨w, hw⟩ ne⟩
  obtain ⟨a, a0, low⟩ := low
  refine ⟨a, N, a0, fun w => ?_⟩
  by_cases w0 : w = 0
  · rw [w0]; simp
  have n0 : 0 < ‖w‖ := norm_pos_iff.mpr w0
  have k := low ((‖w‖⁻¹ : ℂ) • w) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ n0.ne'])
  have e : g N ((‖w‖⁻¹ : ℂ) • w) = ‖w‖⁻¹ * g N w := by
    simp only [g]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, norm_smul, norm_inv, Complex.norm_real, norm_norm]
  rw [e, ← div_eq_inv_mul, le_div_iff₀ n0] at k
  exact k

end levels

/-- **The same for states of light and matter.** -/
theorem full {κ W : Type*} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W] {h d : W →L[ℂ] W} (apart : Apart h d) : ∃ (a : ℝ) (N : ℕ), 0 < a ∧ ∀ v : States κ W, a * ‖v‖ ≤ ∑ i ∈ Finset.range N, ‖(rules : Rules κ W _).on (d * h ^ i) v‖ := by
  obtain ⟨a, N, a0, low⟩ := full_levels apart
  refine ⟨a / √(N + 1), N, by positivity, fun v => ?_⟩
  have n0 : (0 : ℝ) < N + 1 := by positivity
  set s := ∑ i ∈ Finset.range N, ‖(rules : Rules κ W _).on (d * h ^ i) v‖ with hs
  have s0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have each : ∀ i, ‖(rules : Rules κ W _).on (d * h ^ i) v‖ ^ 2 = ∑' n, ‖(d * h ^ i) (v.parts n)‖ ^ 2 := fun i => by rw [size, len_sq]; rfl
  have adds : ∀ i, Summable fun n => ‖(d * h ^ i) (v.parts n)‖ ^ 2 := fun i => (v.good.on (d * h ^ i)).sq
  have k : a ^ 2 * ‖v‖ ^ 2 ≤ (N + 1) * s ^ 2 := by
    calc a ^ 2 * ‖v‖ ^ 2 = ∑' n, a ^ 2 * ‖v.parts n‖ ^ 2 := by rw [size, len_sq, tsum_mul_left]
      _ ≤ ∑' n, (N + 1) * ∑ i ∈ Finset.range N, ‖(d * h ^ i) (v.parts n)‖ ^ 2 := by
        refine (v.good.sq.mul_left _).tsum_le_tsum (fun n => ?_) ((summable_sum fun i _ => adds i).mul_left _)
        rw [← mul_pow]
        refine (pow_le_pow_left₀ (by positivity) (low (v.parts n)) 2).trans ?_
        have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun _ => (1 : ℝ)) fun i => ‖(d * h ^ i) (v.parts n)‖
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at cs
        refine cs.trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (N + 1) * ∑ i ∈ Finset.range N, ‖(rules : Rules κ W _).on (d * h ^ i) v‖ ^ 2 := by
        rw [tsum_mul_left, Summable.tsum_finsetSum fun i _ => adds i]
        simp only [each]
      _ ≤ (N + 1) * s ^ 2 := mul_le_mul_of_nonneg_left (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _) n0.le
  rw [div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.mpr n0)]
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt n0.le]
  linarith

#print axioms States.good
#print axioms States.same
#print axioms parts_add
#print axioms parts_smul
#print axioms none_long
#print axioms overlap
#print axioms size
#print axioms energy_abs
#print axioms weighed
#print axioms takes_move
#print axioms takes_move'
#print axioms counts_sym
#print axioms takes_two
#print axioms counts_takes
#print axioms solved
#print axioms some_power
#print axioms full_levels
#print axioms full
end Tamerules
