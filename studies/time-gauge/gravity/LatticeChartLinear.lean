import LatticeChartBudget
import LatticeChartDerivative

/-! # Linear operations and the one-derivative loss -/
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
open scoped ContDiff

def Term.scale (a : (Term E)) (c : ℝ) : (Term E) := {a with c := c*a.c}

theorem Term.scale_mass (a : (Term E)) (c : ℝ) : (a.scale c).mass = |c| * a.mass := by
  simp only [mass,scale,abs_mul,mul_assoc,size]

theorem Term.scale_light (a : (Term E)) (c : ℝ) : (a.scale c).light = |c| * a.light := by
  rw [light,light,scale_mass,mul_div_assoc]
  rfl

theorem Term.scale_value (a : (Term E)) (c : ℝ) (s : E) : (a.scale c).value s = c • a.value s := by
  simp only [value,scale,smul_smul]

variable {w : (Term E) → ℝ} {f g : (Family E)} {r u : ℝ}

theorem Fits.scale_by (hw : ∀ a : (Term E), ∀ c : ℝ, w (a.scale c) = |c| * w a)
    (hf : Fits w f r) (c : ℝ) : Fits w (c • f) (|c| * r) := by
  obtain ⟨ι,a,hf,hs,he⟩ := hf
  refine ⟨ι,fun i => (a i).scale c,?_,?_,?_⟩
  · intro s x
    simpa only [Term.scale_value,map_smul,smul_eq_mul,Pi.smul_apply] using (hf s x).mul_left c
  · simp only [hw]; exact hs.mul_left _
  · simp only [hw,tsum_mul_left]; exact mul_le_mul_of_nonneg_left he (abs_nonneg c)

theorem Cost.scale (hf : Cost f r) (c : ℝ) : Cost (c • f) (|c| * r) :=
  hf.scale_by Term.scale_mass c

theorem Weak.scale (hf : Weak f r) (c : ℝ) : Weak (c • f) (|c| * r) :=
  hf.scale_by Term.scale_light c

theorem Cost.neg (hf : Cost f r) : Cost (-f) r := by
  have e : (-1:ℝ) • f = -f := by funext s; rw [Pi.smul_apply,Pi.neg_apply,neg_one_smul]
  simpa only [e,abs_neg,abs_one,one_mul] using hf.scale (-1)
theorem Weak.neg (hf : Weak f r) : Weak (-f) r := by
  have e : (-1:ℝ) • f = -f := by funext s; rw [Pi.smul_apply,Pi.neg_apply,neg_one_smul]
  simpa only [e,abs_neg,abs_one,one_mul] using hf.scale (-1)

theorem Cost.sub (hf : Cost f r) (hg : Cost g u) : Cost (f-g) (r+u) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem Weak.sub (hf : Weak f r) (hg : Weak g u) : Weak (f-g) (r+u) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem Cost.one : Cost (1 : Family E) 1 := by
  let a : (Term E) := ⟨0,0,Real.pi/2,1⟩
  have hv : a.value = 1 := by
    funext s
    apply eval_ext
    intro x
    simp [a,Term.value,sine_eval,phase,Real.sin_pi_div_two]
  have hm : a.mass = 1 := by simp [a,Term.mass,Term.size]
  simpa only [hv,hm] using Fits.single (w := Term.mass) a

theorem Cost.real (a : ℝ) : Cost (fun _ : E => constR R a) |a| := by
  have e : a • (1 : (Family E)) = fun _ => constR R a := by
    funext s
    rw [Pi.smul_apply,Pi.one_apply,Algebra.smul_def,mul_one]
    rfl
  simpa only [e,mul_one] using (Cost.one (E:=E)).scale a

theorem Cost.fixed {a : R} (ha : LatticeLift.Trig a) : ∃ b, Cost (fun _ : E => a) b := by
  induction ha with
  | one => exact ⟨1,Cost.one⟩
  | wave p hp r =>
    let a : (Term E) := ⟨0,p,r,1⟩
    refine ⟨a.mass,?_⟩
    have hv : a.value = fun _ => sine p r := by funext s; simp [a,Term.value]
    rw [← hv]
    exact Fits.single _
  | add _ _ ha hb =>
    obtain ⟨r,h⟩ := ha
    obtain ⟨t,k⟩ := hb
    exact ⟨_,h.add k⟩
  | scale c _ ha =>
    obtain ⟨r,h⟩ := ha
    exact ⟨_,h.scale c⟩

theorem Cost.sine (l : E →L[ℝ] ℝ) : Cost (fun s => Real.sin (l s) • (1:R)) (Real.exp ‖l‖) := by
  let a : Term E := ⟨l,0,0,1⟩
  have hv : a.value = fun s => Real.sin (l s) • (1:R) := by
    funext s
    apply eval_ext
    intro x
    simp [a,Term.value,sine_eval,phase,smul_eq_mul]
  have hm : a.mass = Real.exp ‖l‖ := by simp [a,Term.mass,Term.size]
  simpa only [hv,hm] using Fits.single (w := Term.mass) a

theorem Cost.smooth (hf : Cost f r) :
    ContDiff ℝ ∞ (fun y : E × Point => TorusSpace.eval y.2 (f y.1)) := by
  obtain ⟨ι,a,hf,hs,_⟩ := hf
  exact hf.smooth hs

def Term.der (a : (Term E)) (j : I) : (Term E) :=
  {a with c := a.c*(a.p j:ℝ), r := a.r+Real.pi/2}

theorem Term.der_light (a : (Term E)) (j : I) : (a.der j).light ≤ a.mass := by
  have he : |(a.p j:ℝ)| ≤ a.size :=
    Finset.single_le_sum (f := fun i => |(a.p i:ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  rw [light,div_le_iff₀ (add_pos_of_pos_of_nonneg one_pos (a.der j).size_nonneg)]
  calc
    _ = a.mass * |(a.p j:ℝ)| := by simp only [mass,der,abs_mul,size]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (he.trans (le_add_of_nonneg_left one_pos.le)) a.nonneg

theorem Term.der_value (a : (Term E)) (s : E) (j : I) :
    (a.der j).value s = chart.d j (a.value s) := by
  simp only [der,value,Derivation.map_smul,LatticeTT.d_sine,smul_smul,← add_assoc,
    LatticeTT.phase_quarter]

theorem Cost.d (hf : Cost f r) (j : I) : Weak (fun s => chart.d j (f s)) r := by
  obtain ⟨ι,a,hf,hs,he⟩ := hf
  have hd : Summable fun i => ((a i).der j).light :=
    Summable.of_nonneg_of_le (fun i => ((a i).der j).light_nonneg)
      (fun i => (a i).der_light j) hs
  refine ⟨ι,fun i => (a i).der j,?_,hd,(hd.tsum_le_tsum (fun i => (a i).der_light j) hs).trans he⟩
  intro s x
  simpa only [Term.der_value] using hf.d hs s x j

#print axioms Cost.d
#print axioms Cost.fixed
end ADM.Quantum.LatticeChart
