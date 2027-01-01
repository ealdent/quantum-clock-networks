import LatticeChartRead

/-! # A smooth-family difference quotient with all its spatial jets -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open scoped ContDiff
open Contact
open ShapeTime (joint)
open EinsteinKinetic (MatJet)
variable {F D : ℝ → R} {f : R}


/-- Cauchy's theorem at a spacetime sample. This argument also works
when the parameter t is negative. -/
theorem quotient_mean (hd : ∀ t x, HasDerivAt (fun u => eval x (F u)) (eval x (D t)) t)
    (f : R) (t : ℝ) (x : Point) :
    ∃ r : ℝ, |r| ≤ |t| ∧
      eval x (secant (secant F (D 0)) ((1/2:ℝ) • f) t) =
        (1/2:ℝ)*eval x (secant D f r) := by
  by_cases ht : t = 0
  · exact ⟨0,by simp,by simp [ht,smul_eq_mul]⟩
  let A := fun s : ℝ => eval x (F (s*t)) - s*t*eval x (D 0)
  let B := fun s : ℝ => (eval x (D (s*t))-eval x (D 0))*t
  have hA (s : ℝ) : HasDerivAt A (B s) s := by
    have w := (hasDerivAt_id' s).mul_const t
    convert ((hd (s*t) x).comp s w).sub (w.mul_const (eval x (D 0))) using 1
    unfold B
    ring
  have h₂ (s : ℝ) : HasDerivAt (fun r : ℝ => r^2) (2*s) s := by
    simpa using (hasDerivAt_id' s).pow 2
  obtain ⟨s,hs,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope A B zero_lt_one
    (fun s _ => (hA s).continuousAt.continuousWithinAt) (fun s _ => hA s)
    (fun s => s^2) (fun s => 2*s)
    (fun s _ => (h₂ s).continuousAt.continuousWithinAt) (fun s _ => h₂ s)
  refine ⟨s*t,?_,?_⟩
  · rw [abs_mul,abs_of_pos hs.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hs.2.le
  have hn := hs.1.ne'
  simp only [one_pow,zero_pow (by norm_num : 2 ≠ 0),sub_zero,one_mul,B,A,zero_mul] at he
  rw [secant_eval _ _ _ ht,secant_zero,secant_eval _ _ _ ht,secant_eval _ _ _ (mul_ne_zero hn ht)]
  field_simp
  rw [mul_comm t s]
  linarith only [he]

theorem quotient_var (hd : ∀ t x, HasDerivAt (fun u => eval x (F u)) (eval x (D t)) t)
    (h : Variation D f) : Variation (secant F (D 0)) ((1/2:ℝ) • f) := by
  intro x
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := Metric.continuousAt_iff.mp ((h x).const_mul (1/2)) ε hε
  refine ⟨δ,hδ,?_⟩
  intro y hy
  obtain ⟨r,hr,hv⟩ := quotient_mean hd f y.1 y.2
  rw [secant_zero,hv,map_smul,smul_eq_mul]
  have e : dist (r,y.2) (0,x) < δ := by
    refine lt_of_le_of_lt ?_ hy
    simp only [Prod.dist_eq,Real.dist_eq,sub_zero]
    exact max_le_max hr le_rfl
  simpa only [secant_zero] using he e

theorem partials_secant (is : List I) (F : ℝ → R) (f : R) (t : ℝ) :
    partials is (secant F f t) = secant (fun r => partials is (F r)) (partials is f) t := by
  simp only [secant]
  split <;> simp

theorem quotient_jet (hd : ∀ t is x, HasDerivAt (fun u => eval x (partials is (F u)))
    (eval x (partials is (D t))) t) (h : JetVariation D f) :
    JetVariation (secant F (D 0)) ((1/2:ℝ) • f) := by
  intro is
  simp only [partials_secant,map_smul]
  exact quotient_var (F := fun t => partials is (F t)) (D := fun t => partials is (D t))
    (f := partials is f) (fun t => hd t is) (h is)

#print axioms quotient_jet
end ADM.Quantum.LatticeChart
