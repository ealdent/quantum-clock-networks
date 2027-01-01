import HalfStationaryLimit

/-!
# The stationary profile quotient by actual configuration limits

The limit is taken on waves themselves. Thus the projection respects
equality of functions, conjugation, products and pointwise order
without requiring any compatibility hypothesis on their syntax.
-/
noncomputable section
namespace ADM.Quantum.Stationary
open TorusSpace Wheeler HJ Weight Filter
open Half (generator Low)
open HalfFock (P)
open scoped Topology ComplexConjugate
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

def Along {u : Interaction} (p : Test u) (a : P) : Prop :=
  ∀ h : R, Tendsto (fun t => p.val.val (curve h t)) atTop (𝓝 (a.val h))

section Along
variable {u : Interaction} {p q : Test u} {x y : P} {a : L}

theorem Along.unique (hp : Along p x) (hq : Along p y) : x = y :=
  HalfFock.ext (fun h => tendsto_nhds_unique (hp h) (hq h))

theorem Along.start (u : Interaction) : Along (Weight.start (Admits u)) 1 := by
  intro h
  simp only [Weight.start,seed_apply]
  exact tendsto_const_nhds

theorem Along.add (hp : Along p x) (hq : Along q y) : Along (p+q) (x+y) :=
  fun h => (hp h).add (hq h)

theorem Along.scale (hp : Along p x) (c : ℂ) : Along (c • p) (c • x) :=
  fun h => (hp h).const_smul c

theorem Along.null (hp : Along p x) (ha : Admits u a)
    (he : ∀ h, Tendsto (fun t => region.calculus.value (curve h t) a) atTop (𝓝 0)) :
    Along (Weight.insert ha p) 0 := by
  intro h
  simp only [insert_val,mult_apply]
  have k := (Complex.continuous_ofReal.continuousAt.tendsto.comp (he h)).mul (hp h)
  simpa only [Function.comp_def,Complex.ofReal_zero,zero_mul] using k

theorem Along.lower (hp : Along p x) (ha : Low a) :
    Along (Weight.insert (low u ha) p) 0 :=
  hp.null _ (low_limit ha)

theorem Along.energy (hp : Along p x) (r : Critical u) (ha : Admits u a) {f : R}
    (e : ofLabel a = ofLabel (generator u f)) : Along (Weight.insert ha p) 0 := by
  apply hp.null
  intro h
  have k (z : Q) : region.calculus.value z a = region.calculus.value z (generator u f) := by
    rw [← ofLabel_eval,e,ofLabel_eval]
  simp only [k]
  exact energy_limit u r f h

theorem Along.clock (hp : Along p x) (ha : Admits u a) {f : R}
    (e : ofLabel a = ofLabel (generator identity f)) :
    Along (Weight.insert ha p) (HalfFock.field f * x) := by
  intro h
  have k (z : Q) : region.calculus.value z a =
      region.calculus.value z (generator identity f) := by rw [← ofLabel_eval,e,ofLabel_eval]
  simp only [insert_val,mult_apply,k,clock_value]
  exact tendsto_const_nhds.mul (hp h)

end Along

variable (u : Interaction) (r : Critical u)

include r in
theorem has_profile (p : Test u) : ∃ x : P, Along p x := by
  refine Weight.induction (fun p => ∃ x : P, Along p x) ⟨1,Along.start u⟩ ?_ ?_ ?_ p
  · rintro p q ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨_,hx.add hy⟩
  · rintro c p ⟨x,hx⟩
    exact ⟨_,hx.scale c⟩
  · rintro a ha p ⟨x,hx⟩
    rcases ha with (ha | ⟨f,e⟩) | (ha | ⟨f,e⟩)
    · exact ⟨_,hx.lower ha⟩
    · exact ⟨_,hx.clock _ e⟩
    · exact ⟨_,hx.lower ha⟩
    · exact ⟨_,hx.energy r _ e⟩

def surface : Test u →ₗ[ℂ] P where
  toFun p := (has_profile u r p).choose
  map_add' p q := (has_profile u r (p+q)).choose_spec.unique
    ((has_profile u r p).choose_spec.add (has_profile u r q).choose_spec)
  map_smul' c p := (has_profile u r (c • p)).choose_spec.unique
    ((has_profile u r p).choose_spec.scale c)

theorem surface_limit (p : Test u) : Along p (surface u r p) :=
  (has_profile u r p).choose_spec

theorem surface_start : surface u r (start (Admits u)) = 1 :=
  (surface_limit u r _).unique (Along.start u)

variable {a : L}

theorem surface_low (ha : Low a) (p : Test u) :
    surface u r (Weight.insert (low u ha) p) = 0 :=
  (surface_limit u r _).unique ((surface_limit u r p).lower ha)

theorem surface_clock (ha : Admits u a) {f : R}
    (e : ofLabel a = ofLabel (generator identity f)) (p : Test u) :
    surface u r (Weight.insert ha p) = HalfFock.field f * surface u r p :=
  (surface_limit u r _).unique ((surface_limit u r p).clock ha e)

theorem surface_energy (ha : Admits u a) {f : R}
    (e : ofLabel a = ofLabel (generator u f)) (p : Test u) :
    surface u r (Weight.insert ha p) = 0 :=
  (surface_limit u r _).unique ((surface_limit u r p).energy r ha e)

theorem surface_mul (p q : Test u) :
    surface u r (OrderTest.times p q) = surface u r p * surface u r q :=
  (surface_limit u r _).unique fun h => (surface_limit u r p h).mul (surface_limit u r q h)

theorem surface_conj (p : Test u) :
    surface u r (OrderTest.adj p) = HalfFock.adj (surface u r p) :=
  (surface_limit u r _).unique fun h =>
    Complex.continuous_conj.continuousAt.tendsto.comp (surface_limit u r p h)

theorem surface_order {p : Test u} (hp : OrderTest.Pointwise p) (h : R) :
    OrderTest.Nonneg ((surface u r p).val h) :=
  Half.Classification.Ray.nonneg_limit (surface_limit u r p h) fun _ => hp _

theorem scalar_right (p : P) : surface u r (scalarSection u p) = p := by
  induction p using HalfFock.polys_induction with
  | constant z =>
    rw [show HalfFock.lit z = z • (1:P) by rw [← HalfFock.lit_mul,mul_one],map_smul,
      scalar_one,map_smul,surface_start]
  | add p q ih ik => rw [map_add,map_add,ih,ik]
  | step f p ih => rw [scalar_field,surface_clock _ _ (clock u f) rfl,ih]

theorem surface_surj : Function.Surjective (surface u r) :=
  fun p => ⟨scalarSection u p,scalar_right u r p⟩

#print axioms surface_limit
#print axioms surface_clock
#print axioms surface_energy
#print axioms surface_mul
#print axioms surface_conj
#print axioms surface_order
#print axioms scalar_right
end ADM.Quantum.Stationary
