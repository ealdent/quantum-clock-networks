import LatticeChartBase

/-! # Absolute Fourier expansion budgets

A certificate may use any small index set. In particular, counting a
repeated frequency twice is allowed. The lower weight absorbs one
spatial derivative and still controls pointwise values. -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1900000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Term.light (a : (Term E)) := a.mass / (1+a.size)

theorem Term.light_le (a : (Term E)) : a.light ≤ a.mass :=
  div_le_self a.nonneg (le_add_of_nonneg_right a.size_nonneg)

theorem Term.abs_le (a : (Term E)) : |a.c| ≤ a.light := by
  rw [light,le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos a.size_nonneg)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have e := Real.add_one_le_exp (‖a.n‖+a.size)
  linarith [norm_nonneg a.n]

theorem Term.eval_light (a : (Term E)) (s : E) (x : Point) : |eval x (a.value s)| ≤ a.light := by
  rw [value,map_smul,smul_eq_mul,sine_eval,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans a.abs_le

theorem Term.light_nonneg (a : (Term E)) : 0 ≤ a.light := (abs_nonneg _).trans a.abs_le

def Fits (w : (Term E) → ℝ) (f : (Family E)) (r : ℝ) : Prop :=
  ∃ (ι : Type) (a : ι → (Term E)), Series f a ∧ Summable (fun i => w (a i)) ∧
    (∑' i, w (a i)) ≤ r

abbrev Cost := Fits (Term.mass (E := E))
abbrev Weak := Fits (Term.light (E := E))

variable {w : (Term E) → ℝ} {f g : (Family E)} {r t : ℝ}

theorem Fits.mono (h : Fits w f r) (e : r ≤ t) : Fits w f t := by
  obtain ⟨ι,a,hf,hs,he⟩ := h
  exact ⟨ι,a,hf,hs,he.trans e⟩

theorem Fits.zero : Fits w 0 0 := by
  refine ⟨Empty,Empty.elim,?_,(hasSum_fintype _).summable,?_⟩
  · intro s x
    simpa using (hasSum_fintype (fun i : Empty => eval x ((Empty.elim i : (Term E)).value s)))
  · simp

theorem Fits.single (a : (Term E)) : Fits w a.value (w a) := by
  refine ⟨Unit,fun _ => a,?_,(hasSum_fintype _).summable,?_⟩
  · intro s x
    simp
  · simp

theorem Fits.add (hf : Fits w f r) (hg : Fits w g t) : Fits w (f+g) (r+t) := by
  obtain ⟨ι,a,hf,ha,ra⟩ := hf
  obtain ⟨κ,b,hg,hb,rb⟩ := hg
  let d := Sum.elim a b
  have hd : HasSum (fun i => w (d i)) ((∑' i, w (a i)) + (∑' i, w (b i))) :=
    HasSum.sum ha.hasSum hb.hasSum
  refine ⟨ι ⊕ κ,d,?_,hd.summable,hd.tsum_eq.le.trans (add_le_add ra rb)⟩
  intro s x
  rw [Pi.add_apply,map_add]
  exact HasSum.sum (hf s x) (hg s x)

theorem Fits.bound (hf : Fits w f r) (hw : ∀ a, ∀ s x, |eval x (a.value s)| ≤ w a)
    (s : E) (x : Point) : |eval x (f s)| ≤ r := by
  obtain ⟨ι,a,hf,ha,ra⟩ := hf
  rw [← Real.norm_eq_abs]
  exact ((hf s x).norm_le_of_bounded ha.hasSum
    (fun i => by rw [Real.norm_eq_abs]; exact hw (a i) s x)).trans ra

theorem Cost.eval (hf : Cost f r) (s : E) (x : Point) : |TorusSpace.eval x (f s)| ≤ r :=
  hf.bound Term.eval_le s x

theorem Weak.eval (hf : Weak f r) (s : E) (x : Point) : |TorusSpace.eval x (f s)| ≤ r :=
  hf.bound Term.eval_light s x

theorem Cost.nonneg (hf : Cost f r) : 0 ≤ r := (abs_nonneg _).trans (hf.eval 0 0)

theorem Weak.nonneg (hf : Weak f r) : 0 ≤ r := (abs_nonneg _).trans (hf.eval 0 0)

theorem Cost.weak (hf : Cost f r) : Weak f r := by
  obtain ⟨ι,a,hf,hs,he⟩ := hf
  have hw : Summable (fun i => (a i).light) :=
    Summable.of_nonneg_of_le (fun i => (a i).light_nonneg) (fun i => (a i).light_le) hs
  exact ⟨ι,a,hf,hw,(hw.tsum_le_tsum (fun i => (a i).light_le) hs).trans he⟩

theorem Fits.finite {ι : Type} {F : ι → (Family E)} {b : ι → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, Fits w (F i) (b i)) : Fits w (∑ i ∈ s, F i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Fits.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Fits.all {F : I → (Family E)} (h : ∀ i, Fits w (F i) r) : Fits w (∑ i, F i) (3*r) := by
  simpa using Fits.finite (b := fun _ => r) Finset.univ (F := F) (fun i _ => h i)

theorem Fits.entries {F : E → I → R} (h : ∀ i, Fits w (fun s => F s i) r) :
    Fits w (fun s => ∑ i, F s i) (3*r) := by
  simpa only [← Finset.sum_apply] using Fits.all (F := fun i s => F s i) h

#print axioms Cost.weak
#print axioms Fits.add
end ADM.Quantum.LatticeChart
