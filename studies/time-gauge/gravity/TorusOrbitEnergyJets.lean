import TorusOrbitEnergyOrder

/-! # Product and differentiation rules with no loss of order -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
open TorusSpace (R eval avg chart Point)
open Contact (partials)
open TorusAtlas (Gauge)
variable {a s c : ℝ} {u : Atlas s c} {w : Window u a}
  {m n k : ℕ} {f g h : ChartState → R}


theorem partials_last (js : List I) (i : I) (a : R) :
    partials (js ++ [i]) a = partials js (chart.d i a) := by
  induction js with
  | nil => rfl
  | cons j js ih => exact congrArg (chart.d j) ih

theorem JetBound.of_cap (hf : JetBound s a n f) : CapAt s a n f := hf []

theorem JetBound.congr (hf : JetBound s a n f) (he : ∀ d ∈ domain s a, f d = g d) :
    JetBound s a n g :=
  fun js => (hf js).congr fun d hd => congrArg _ (he d hd)

theorem JetBound.mono (hf : JetBound s a n f) (hn : m ≤ n) : JetBound s a m f :=
  fun js => (hf js).mono hn

theorem JetBound.add (hf : JetBound s a n f) (hg : JetBound s a n g) :
    JetBound s a n (fun d => f d + g d) := by
  intro js
  simp only [map_add]
  exact (hf js).add (hg js)

theorem JetBound.scaled {A : ChartState → ℝ} (hf : JetBound s a n f)
    (hA : ∃ B, ∀ d ∈ domain s a, |A d| ≤ B) :
    JetBound s a n (fun d => A d • f d) := by
  intro js
  simp only [map_smul]
  exact (hf js).scale hA

theorem JetBound.scale (hf : JetBound s a n f) (b : ℝ) :
    JetBound s a n (fun d => b • f d) := hf.scaled ⟨|b|,fun _ _ => le_rfl⟩

theorem JetBound.neg (hf : JetBound s a n f) :
    JetBound s a n (fun d => -f d) := by simpa using hf.scale (-1)

theorem JetBound.sub (hf : JetBound s a n f) (hg : JetBound s a n g) :
    JetBound s a n (fun d => f d - g d) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem JetBound.d (hf : JetBound s a n f) (i : I) :
    JetBound s a n (fun d => chart.d i (f d)) := by
  intro js
  simp only [← partials_last]
  exact hf _

theorem JetBound.mul (hf : JetBound s a m f) (hg : JetBound s a n g) :
    JetBound s a (m+n) (fun d => f d * g d) := by
  intro js
  induction js using List.reverseRecOn generalizing f g with
  | nil => exact hf.of_cap.mul hg.of_cap
  | append_singleton js i ih =>
    simp only [partials_last,Derivation.leibniz,smul_eq_mul,map_add]
    have h := ih (JetBound.d hf i) hg
    have e (d : ChartState) : g d * chart.d i (f d) = chart.d i (f d) * g d := mul_comm _ _
    simp only [e]
    exact (ih hf (JetBound.d hg i)).add h

theorem JetBound.const (r : R) : JetBound s a 0 (fun _ => r) := by
  intro js
  obtain ⟨B,hB⟩ := LatticeShear.fixed_bound (partials js r)
  exact ⟨|B|,abs_nonneg _,fun _ _ x => by
    rw [pow_zero,mul_one]
    exact (hB _).trans (le_abs_self _)⟩

theorem JetBound.zero : JetBound s a n (fun _ => 0) :=
  fun _ => ⟨0,le_rfl,fun _ _ _ => by simp⟩

theorem JetBound.sum {ι : Type} {A : ChartState → ι → R} (S : Finset ι)
    (h : ∀ j ∈ S, JetBound s a n (fun d => A d j)) :
    JetBound s a n (fun d => ∑ j ∈ S, A d j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (JetBound.zero (s:=s) (a:=a) (n:=n))
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem exp_scale_limit (s a r : ℝ) :
    ∃ B : ℝ, ∀ d ∈ domain s a, |exp (r*d.1)| ≤ B := by
  refine ⟨exp (|r| * (a+|s|)),fun d hd => ?_⟩
  have ht := (domain_iff.mp hd).1
  rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [sub_add_cancel] using
      (abs_add_le (d.1-s) s).trans (add_le_add_right ht |s|)) (abs_nonneg _)

theorem JetBound.exp (hf : JetBound s a n f) (r : ℝ) :
    JetBound s a n (fun d => Real.exp (r*d.1) • f d) := hf.scaled (exp_scale_limit _ _ _)

#print axioms JetBound.mul
#print axioms JetBound.sum
#print axioms JetBound.exp
end ADM.Quantum.Osgood
