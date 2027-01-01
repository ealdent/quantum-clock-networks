import TorusQuadraticLocal

/-! # Support is preserved by the oscillator groupoid. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (AllMode neutral End Space)
open TorusUnitary (Path)
open TorusUnitary (Limit)
open AntiWick.Infinite (AllOcc)
open AntiWick.Infinite.Occupation (ParticleCap)
variable {a s c : ℝ} {u : Atlas s c}

variable {A B : Finset Site} {P Q : End}

theorem Supported.mono (hp : Supported A P) (hi : A ⊆ B) : Supported B P := by
  obtain ⟨F,hF,h⟩ := hp
  exact ⟨F,hF,fun i ho => h i fun j hj => ho j (hi hj)⟩

theorem Supported.add (hp : Supported A P) (hq : Supported A Q) : Supported A (P+Q) := by
  obtain ⟨F,hF,h⟩ := hp
  obtain ⟨G,hG,g⟩ := hq
  refine ⟨F+G,fun x => ?_,fun i hi n m => (h i hi n m).add_left (g i hi n m)⟩
  change (P x).val + (Q x).val = _
  rw [hF,hG]
  rfl

theorem Supported.scale (hp : Supported A P) (z : ℂ) : Supported A (z • P) := by
  obtain ⟨F,hF,h⟩ := hp
  refine ⟨z • F,fun x => ?_,fun i hi n m => (h i hi n m).smul_left z⟩
  change z • (P x).val = _
  rw [hF]
  rfl

theorem unit_supported (A : Finset Site) : Supported A 1 :=
  ⟨1,fun _ => rfl,fun _ _ _ _ => Commute.one_left _⟩

theorem zero_supported (A : Finset Site) : Supported A 0 :=
  ⟨0,fun _ => rfl,fun _ _ _ _ => Commute.zero_left _⟩

theorem clip_tendsto (w : Window u a) (S : Finset Site) {p q : ℝ} (hp : |p| ≤ a)
    (hq : |q| ≤ a) (x : Space) :
    Tendsto (fun h : ℝ =>
      let b := atPlanck (Pair.frame s) h
      (ambient (active_regular b ⟨1,one_pos⟩ w S 0)).evolve b.hbar⁻¹ p q x)
      (𝓝[>] 0) (𝓝 (propagate s c S p q x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [clip_uniform ⟨1,one_pos⟩ w S x he] with h hh
  rw [dist_eq_norm]
  exact hh (Pair.frame s) (fun _ => rfl) p q hp hq

theorem propagate_slots (w : Window u a) (S : Finset Site) {p q : ℝ} (hp : |p| ≤ a)
    (hq : |q| ≤ a) (i : AllMode) (hi : ∀ j ∈ S, ∀ b : Bool, i ≠ .inr (j,b)) (n m : ℕ)
    (x : Space) :
    propagate s c S p q (Fluct.E i n m x) = Fluct.E i n m (propagate s c S p q x) := by
  have h₁ := clip_tendsto w S hp hq (Fluct.E i n m x)
  have h₂ := ((Fluct.E i n m).continuous.tendsto _).comp (clip_tendsto w S hp hq x)
  refine tendsto_nhds_unique (h₁.congr' (Eventually.of_forall ?_)) h₂
  intro h
  let b := atPlanck (Pair.frame s) h
  apply Path.pass_evolve (A := ambient (active_regular b ⟨1,one_pos⟩ w S 0)) (K := Fluct.E i n m)
  intro t
  rcases i with g|⟨j,d⟩
  · exact active_shear_E b ⟨1,one_pos⟩ w S 0 t g n m
  · exact active_E b ⟨1,one_pos⟩ w 0 t (fun h => hi j h d rfl) d n m

theorem propagate_supported (w : Window u a) (S : Finset Site) {p q : ℝ}
    (hp : |p| ≤ a) (hq : |q| ≤ a) :
    Supported S (physicalU s c S p q).toContinuousLinearEquiv.toContinuousLinearMap :=
  ⟨(propagate s c S p q).toContinuousLinearEquiv.toContinuousLinearMap, fun _ => rfl,
    fun i hi n m => ContinuousLinearMap.ext (propagate_slots w S hp hq i hi n m)⟩

theorem transport_supported (w : Window u a) {p q : ℝ}
    (hp : |p| ≤ a) (hq : |q| ≤ a) (h : Supported A P) :
    Supported A (transport s c A p q P) :=
  ((propagate_supported w A hq hp).mul h).mul (propagate_supported w A hp hq)
#print axioms Supported.mono
#print axioms Supported.add
#print axioms Supported.scale
#print axioms unit_supported
#print axioms zero_supported
#print axioms clip_tendsto
#print axioms propagate_slots
#print axioms propagate_supported
#print axioms transport_supported

end ADM.Quantum.Osgood.Quadratic
