import TorusOrbitEnergyStaticFine

/-! # Algebra of fine estimates and transfer to the existing Taylor bounds -/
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
open TorusModuli (Hom)
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a} {e : Hom}
  {y z : ChartState} {x p : Coord} {i : Site} {b : Band}
open TorusSpace (R eval avg chart Point)
open Contact (partials)
open TorusAtlas (Gauge)
variable {m n k : ℕ} {f g h : ChartState → R}

theorem Fine.of_cap (hf : Fine s a n f) : FinePoint s a n f := hf []

theorem Fine.congr (hf : Fine s a n f) (he : ∀ d ∈ domain s a, f d = g d) :
    Fine s a n g :=
  fun js => (hf js).congr fun d hd => congrArg _ (he d hd)

theorem Fine.mono (hf : Fine s a n f) (hn : m ≤ n) : Fine s a m f :=
  fun js => (hf js).mono hn

theorem Fine.add (hf : Fine s a n f) (hg : Fine s a n g) :
    Fine s a n (fun d => f d + g d) := by
  intro js
  simp only [map_add]
  exact (hf js).add (hg js)

theorem Fine.scaled {A : ChartState → ℝ} (hf : Fine s a n f)
    (hA : ∃ B, ∀ d ∈ domain s a, |A d| ≤ B) :
    Fine s a n (fun d => A d • f d) := by
  intro js
  simp only [map_smul]
  exact (hf js).scale hA

theorem Fine.scale (hf : Fine s a n f) (b : ℝ) :
    Fine s a n (fun d => b • f d) := hf.scaled ⟨|b|,fun _ _ => le_rfl⟩

theorem Fine.neg (hf : Fine s a n f) :
    Fine s a n (fun d => -f d) := by simpa using hf.scale (-1)

theorem Fine.sub (hf : Fine s a n f) (hg : Fine s a n g) :
    Fine s a n (fun d => f d - g d) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Fine.d (hf : Fine s a n f) (i : I) :
    Fine s a n (fun d => chart.d i (f d)) := by
  intro js
  simp only [← partials_last]
  exact hf _

theorem Fine.mul (hf : Fine s a m f) (hg : Fine s a n g) :
    Fine s a (m+n) (fun d => f d * g d) := by
  intro js
  induction js using List.reverseRecOn generalizing f g with
  | nil => exact hf.of_cap.mul hg.of_cap
  | append_singleton js i ih =>
    simp only [partials_last,Derivation.leibniz,smul_eq_mul,map_add]
    have h := ih (Fine.d hf i) hg
    have e (d : ChartState) : g d * chart.d i (f d) = chart.d i (f d) * g d := mul_comm _ _
    simp only [e]
    exact (ih hf (Fine.d hg i)).add h

theorem Fine.const (r : R) : Fine s a 0 (fun _ => r) := (JetBound.const r).fine0

theorem Fine.zero : Fine s a n (fun _ => 0) :=
  fun _ => ⟨0,le_rfl,fun _ _ _ => by simp⟩

theorem Fine.sum {ι : Type} {A : ChartState → ι → R} (S : Finset ι)
    (h : ∀ j ∈ S, Fine s a n (fun d => A d j)) :
    Fine s a n (fun d => ∑ j ∈ S, A d j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Fine.zero (s:=s) (a:=a) (n:=n))
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Fine.exp (hf : Fine s a n f) (r : ℝ) :
    Fine s a n (fun d => Real.exp (r*d.1) • f d) := hf.scaled (exp_scale_limit _ _ _)

theorem Fine.seven (h : Fine s a n f) (hm : 28 ≤ n) : JetBound s a 7 f :=
  Fine.coarse (h.mono hm)

theorem fine_pair {A B : ChartState → Tensor R}
    (hA : ∀ i j, Fine s a m (fun d => A d i j))
    (hB : ∀ i j, Fine s a n (fun d => B d i j)) :
    Fine s a (m+n) (fun d => pair (A d) (B d)) := by
  unfold pair
  refine Fine.sum _ fun i _ => Fine.sum _ fun j _ => ?_
  exact (hA i j).mul (hB i j)

theorem fine_dot {A B : ChartState → Vec R}
    (hA : ∀ i, Fine s a m (fun d => A d i))
    (hB : ∀ i, Fine s a n (fun d => B d i)) :
    Fine s a (m+n) (fun d => dot (A d) (B d)) := by
  unfold dot
  refine Fine.sum _ fun i _ => ?_
  exact (hA i).mul (hB i)

theorem fine_both {A B : ChartState → Tensor R}
    (hA : ∀ i j, Fine s a m (fun d => A d i j))
    (hB : ∀ i j, Fine s a n (fun d => B d i j)) (i j : I) :
    Fine s a (m+m+n) (fun d => both (A d) (B d) i j) := by
  unfold both
  rw [Nat.add_assoc]
  refine Fine.sum _ fun k _ => (hA i k).mul (Fine.sum _ fun l _ => ?_)
  exact (hA j l).mul (hB k l)

#print axioms Fine.mul
#print axioms Fine.seven
#print axioms fine_pair
end ADM.Quantum.Osgood
