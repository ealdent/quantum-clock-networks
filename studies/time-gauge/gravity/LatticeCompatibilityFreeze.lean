import LatticeCompatibilityUnique

/-! # Comparing Fourier solutions with different parameter spaces

Fixing the parameters moves their contribution into the phase of each term.
The resulting spatial Fourier series can be viewed as a constant family over
a common parameter space and costs no more than the joint series.
-/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open scoped Topology
open LatticeLift
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Term.freeze (a : Term E) (s : E) : Term ℝ :=
  ⟨0,a.p,a.n s+a.r,a.c⟩

theorem Term.freeze_value (a : Term E) (s : E) (t : ℝ) :
    (a.freeze s).value t = a.value s := by
  simp only [value,freeze,ContinuousLinearMap.zero_apply,zero_add]

theorem Term.freeze_mass (a : Term E) (s : E) : (a.freeze s).mass ≤ a.mass := by
  simp only [mass,freeze,size,norm_zero,zero_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (le_add_of_nonneg_left (norm_nonneg _))) (abs_nonneg _)

variable {z : E → Q} {d : E → ℝ} {A B X : Mat E} {D M r : ℝ} {η : Relation E}

theorem Cost.freeze {f : Family E} (h : Cost f r) (s : E) :
    Cost (fun _ : ℝ => f s) r := by
  obtain ⟨ι,a,hf,hs,he⟩ := h
  have hb := Summable.of_nonneg_of_le (fun i => ((a i).freeze s).nonneg)
    (fun i => (a i).freeze_mass s) hs
  refine ⟨ι,fun i => (a i).freeze s,?_,hb,
    (hb.tsum_le_tsum (fun i => (a i).freeze_mass s) hs).trans he⟩
  intro t x
  simpa only [Term.freeze_value] using hf s x

theorem Mcost.freeze (h : Mcost X r) (s : E) :
    Mcost (fun _ : ℝ => X s) r := fun i j => (h i j).freeze s

theorem Regular.freeze (h : Regular η X r) (s : E) :
    Regular (free ℝ) (fun _ => X s) r :=
  ⟨h.cost.freeze s,fun _ => h.aligned.comp s,fun _ _ _ e => e.elim⟩

theorem Window.freeze (w : Window z d B A M D) (s : E) :
    Window (fun _ : ℝ => z s) (fun _ => d s) (fun _ => B s) (fun _ => A s) M D :=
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
theorem Window.compare (w : Window z d B A M D) (w' : Window z' d' B' A' M' D')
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

#print axioms Cost.freeze
#print axioms Window.compare
end ADM.Quantum.LatticeChart
