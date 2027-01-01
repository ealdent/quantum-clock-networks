import JetWardLimitGrid

/-!
# A partition bound for one coordinate

The locality hypothesis here is exactly that, after inserting a narrow
root window, the remaining profiles can be cut to a larger window.
It will be proved for the two and three normal brackets.
-/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1300000

variable {ι : Type} [DecidableEq ι]
abbrev Row (ι : Type) := Tensor ι →ₗ[ℝ] ℝ

def mask (p : ι → Pulse) (u : R) : ι → R := fun i => (p i).pull u
def collars (o : ι) : ι → Pulse := fun i => if i = o then Pulse.mark else Pulse.wide
def spot (o : ι) (u : R) : ι → R := fun i => if i = o then Pulse.mark.pull u else 1

def Collar (o : ι) (J : Row ι) : Prop :=
  ∀ u f, J (pure (spot o u * f)) = J (pure (mask (collars o) u * f))

def Moderate (m : ℕ) (J : Row ι) : Prop :=
  ∀ (h : R), Coord h → ∀ (p : ι → Pulse) (f : ι → R), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N j : ℕ), 1 ≤ N → |J (pure (mask p (zoom h N j) * f))| ≤ C * (N:ℝ)^m

theorem coef_mask (i : ι) (a : R) (p f : ι → R) :
    coef i a (pure (p*f)) = pure (p * Function.update f i (a*f i)) := by
  rw [coef_pure]
  congr 1
  funext j
  by_cases e : j = i
  · subst j; simp [mul_left_comm]
  · simp [e]

theorem coef_pulse (i : ι) (u : R) (p : ι → Pulse) (f : ι → R) :
    coef i u (pure (mask p u * f)) =
      pure (mask (Function.update p i (p i).times) u * f) := by
  rw [coef_pure]
  congr 1
  funext j
  by_cases e : j = i
  · subst j; simp [mask,Pulse.times_pull,mul_assoc]
  · simp [mask,e]

def diffRow (o i : ι) (h : R) (J : Row ι) : Row ι := J.comp ((slots o).gap i h)

theorem diffRow_apply (o i : ι) (h : R) (J : Row ι) (x : Tensor ι) :
    diffRow o i h J x = J (coef i h x) - J (coef o h x) := by
  rw [diffRow,LinearMap.comp_apply,Slots.gap_apply,map_sub]
  rfl

theorem Collar.diff {o : ι} {J : Row ι} (hc : Collar o J) (i : ι) (h : R) :
    Collar o (diffRow o i h J) := by
  intro u f
  simp only [diffRow_apply,coef_mask,hc u]

def steps (o : ι) (h : R) (J : Row ι) : List ι → Row ι
  | [] => J
  | i :: is => diffRow o i h (steps o h J is)

theorem Collar.steps {o : ι} {J : Row ι} (hc : Collar o J) (h : R) (is : List ι) :
    Collar o (Regulated.steps o h J is) := by
  induction is with
  | nil => exact hc
  | cons i is ih => exact ih.diff i h

theorem zoom_gap (o i : ι) (h : R) (N j : ℕ) (x : Tensor ι) :
    (N:ℝ) • ((slots o).gap i h x) = (slots o).gap i (zoom h N j) x := by
  simp only [zoom,Slots.gap_apply,map_add,map_smul,map_one,LinearMap.add_apply,
    LinearMap.smul_apply,Module.End.one_apply]
  module

/-- For each slide the constant part of a rescaled argument cancels.
Only compactly supported profiles, multiplied by their own argument, remain. -/
theorem Moderate.rescale {m : ℕ} {J : Row ι} (hm : Moderate m J)
    (o : ι) {h : R} (hh : Coord h) (is : List ι) (p : ι → Pulse) (f : ι → R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N j : ℕ), 1 ≤ N →
      (N:ℝ)^is.length * |steps o h J is (pure (mask p (zoom h N j)*f))| ≤ C * (N:ℝ)^m := by
  induction is generalizing p with
  | nil => simpa only [steps,List.length_nil,pow_zero,one_mul] using hm h hh p f
  | cons i is ih =>
    obtain ⟨C,hC,h₁⟩ := ih (Function.update p i (p i).times)
    obtain ⟨D,hD,h₂⟩ := ih (Function.update p o (p o).times)
    refine ⟨C+D,add_nonneg hC hD,?_⟩
    intro N j hN
    let K := steps o h J is
    let u := zoom h N j
    let x := pure (mask p u*f)
    have he : (N:ℝ) * (diffRow o i h K x) = K (coef i u x) - K (coef o u x) := by
      change (N:ℝ) * K ((slots o).gap i h x) = _
      rw [← smul_eq_mul,← map_smul,zoom_gap,Slots.gap_apply,map_sub]
      rfl
    have hna : |(N:ℝ)|=N := abs_of_nonneg (Nat.cast_nonneg N)
    rw [steps,List.length_cons,pow_succ,mul_assoc,show (N:ℝ) * |diffRow o i h K x| =
      |(N:ℝ)*diffRow o i h K x| by rw [abs_mul,hna],he,add_mul]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity : 0 ≤ (N:ℝ)^is.length)).trans ?_
    dsimp only [x,u,K]
    rw [coef_pulse,coef_pulse,mul_add]
    exact add_le_add (h₁ N j hN) (h₂ N j hN)

theorem spot_total (o : ι) {h : R} (hh : Coord h) (N : ℕ) (f : ι → R) :
    ∑ j ∈ Finset.range (2*N+1), pure (spot o (zoom h N j)*f) = pure f := by
  have he (u : R) : pure (spot o u*f) = coef o (Pulse.mark.pull u) (pure f) := by
    rw [coef_pure]
    congr 1
    funext i
    by_cases hi : i = o
    · subst i; simp [spot]
    · simp [spot,hi]
  simp_rw [he]
  rw [← LinearMap.sum_apply,← map_sum,partition hh,map_one,Module.End.one_apply]

theorem Moderate.single {m : ℕ} {J : Row ι} (hm : Moderate m J)
    {o : ι} (hc : Collar o J) {h : R} (hh : Coord h) (is : List ι) (hi : is.length = m+2) :
    steps o h J is = 0 := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.zero_apply]
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => rw [map_add,hx,hy,add_zero]
  | smul_tprod r f =>
    change steps o h J is (r • pure f) = 0
    rw [map_smul]
    suffices steps o h J is (pure f) = 0 by rw [this,smul_zero]
    obtain ⟨C,hC,hb⟩ := hm.rescale o hh is (collars o) f
    have hd := hc.steps h is
    by_contra hn
    have hx := abs_pos.mpr hn
    obtain ⟨N,hN⟩ := exists_nat_gt (3*C / |steps o h J is (pure f)| + 1)
    have hg : 1 ≤ (N:ℝ) := by
      have hnn : 0 ≤ 3*C / |steps o h J is (pure f)| := by positivity
      linarith
    have hp : 0 < (N:ℝ) := by linarith
    have H : (N:ℝ)^is.length * |steps o h J is (pure f)| ≤
        (2*(N:ℝ)+1)*(C*(N:ℝ)^m) := by
      rw [← spot_total o hh N f,map_sum]
      simp_rw [fun v => hd v f]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
        (by positivity : 0 ≤ (N:ℝ)^is.length)).trans ?_
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum (fun j _ => hb N j (by exact_mod_cast hg))).trans_eq ?_
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      push_cast
      rfl
    have hlt : 3*C < N*|steps o h J is (pure f)| :=
      (div_lt_iff₀ hx).mp (by linarith)
    have H' : (N:ℝ)*|steps o h J is (pure f)| ≤ 3*C := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ)^m*N)
      rw [hi,pow_add] at H
      have hq := mul_le_mul_of_nonneg_right (show 2*(N:ℝ)+1 ≤ 3*N by linarith)
        (by positivity : 0 ≤ C*(N:ℝ)^m)
      linarith
    exact hlt.not_ge H'

#print axioms Moderate.rescale
#print axioms Moderate.single
end ADM.Quantum.JetWard.Regulated
