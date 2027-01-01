import GravStationaryLimit

/-! # Limits on the whole enlarged algebra and simultaneous right inverses -/
noncomputable section
namespace ADM.Quantum.GravStationary
open TorusSpace Wheeler HJ Weight
open Half (generator Low)
open HalfFock (P)
open Stationary (Critical)
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

open Filter
open scoped Topology

variable (u : Interaction) (r : Critical u) (w : ℝ)

theorem old_limit (p : Stationary.Test u) (h : R) :
    Tendsto (fun t => p.val.val (curve w h t)) atTop (𝓝 ((Stationary.surface u r p).val h)) := by
  refine Weight.induction (fun p =>
    Tendsto (fun t => p.val.val (curve w h t)) atTop
      (𝓝 ((Stationary.surface u r p).val h))) ?_ ?_ ?_ ?_ p
  · simp only [Stationary.surface_start]
    simp only [Weight.start,seed_apply]
    exact tendsto_const_nhds
  · intro p q hp hq
    rw [map_add]
    exact hp.add hq
  · intro c p hp
    rw [map_smul]
    exact hp.const_smul c
  · intro a ha p hp
    have hl (h0 : Low a) :
        Tendsto (fun t => (Weight.insert ha p).val.val (curve w h t))
          atTop (𝓝 ((Stationary.surface u r (Weight.insert ha p)).val h)) := by
      rw [Stationary.surface_low u r h0]
      simp only [insert_val,mult_apply]
      have k := (Complex.continuous_ofReal.continuousAt.tendsto.comp (low_limit h0 w h)).mul hp
      simpa only [Function.comp_def,Complex.ofReal_zero,zero_mul] using k
    have same {f : R} {v : Interaction} (e : ofLabel a = ofLabel (generator v f)) (t : ℝ) :
        region.calculus.value (curve w h t) a =
          region.calculus.value (Stationary.curve h t) (generator v f) := by
      rw [← ofLabel_eval,e,ofLabel_eval,curve_top]
    rcases ha with (h0 | ⟨f,e⟩) | (h0 | ⟨f,e⟩)
    · exact hl h0
    · rw [Stationary.surface_clock u r _ e]
      simp only [insert_val,mult_apply,same e,Stationary.clock_value]
      exact tendsto_const_nhds.mul hp
    · exact hl h0
    · rw [Stationary.surface_energy u r _ e]
      simp only [insert_val,mult_apply,same e]
      have k := (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (Stationary.energy_limit u r f h)).mul hp
      simpa only [Function.comp_def,Complex.ofReal_zero,zero_mul] using k

def Along {u : Interaction} (w : ℝ) (p : Test u) (a : P) : Prop :=
  ∀ h : R, Tendsto (fun t => p.val.val (curve w h t)) atTop (𝓝 (a.val h))

section Along
variable {u : Interaction} {w : ℝ} {p q : Test u} {x y : P}

theorem Along.unique (hp : Along w p x) (hq : Along w p y) : x = y :=
  HalfFock.ext (fun h => tendsto_nhds_unique (hp h) (hq h))

theorem Along.add (hp : Along w p x) (hq : Along w q y) : Along w (p+q) (x+y) :=
  fun h => (hp h).add (hq h)

theorem Along.scale (hp : Along w p x) (c : ℂ) : Along w (c • p) (c • x) :=
  fun h => (hp h).const_smul c
end Along

theorem lift_limit (n : ℕ) (p : Stationary.Test u) :
    Along w (lift u n p) ((w:ℂ)^n • Stationary.surface u r p) := by
  intro h
  simp only [lift_at,curve_theta]
  exact (old_limit u r w p h).const_smul ((w:ℂ)^n)

include r in
theorem has_profile (p : Test u) : ∃ x : P, Along w p x := by
  refine lift_induction u (fun p => ∃ x : P, Along w p x)
    (fun n q => ⟨_,lift_limit u r w n q⟩) ?_ ?_ p
  · rintro p q ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨_,hx.add hy⟩
  · rintro c p ⟨x,hx⟩
    exact ⟨_,hx.scale c⟩

def surface : Test u →ₗ[ℂ] P where
  toFun p := (has_profile u r w p).choose
  map_add' p q := (has_profile u r w (p+q)).choose_spec.unique
    ((has_profile u r w p).choose_spec.add (has_profile u r w q).choose_spec)
  map_smul' c p := (has_profile u r w (c • p)).choose_spec.unique
    ((has_profile u r w p).choose_spec.scale c)

theorem surface_limit (p : Test u) : Along w p (surface u r w p) :=
  (has_profile u r w p).choose_spec

theorem surface_lift (n : ℕ) (p : Stationary.Test u) :
    surface u r w (lift u n p) = (w:ℂ)^n • Stationary.surface u r p :=
  (surface_limit u r w _).unique (lift_limit u r w n p)

theorem surface_old (p : Stationary.Test u) :
    surface u r w (lift u 0 p) = Stationary.surface u r p := by
  rw [surface_lift,pow_zero,one_smul]

theorem surface_start : surface u r w (start (Admits u)) = 1 :=
  (surface_old u r w (start _)).trans (Stationary.surface_start u r)

theorem scalar_right (p : P) : surface u r w (scalarSection u p) = p := by
  rw [scalarSection,LinearMap.comp_apply,surface_old,Stationary.scalar_right]

theorem surface_surj : Function.Surjective (surface u r w) :=
  fun p => ⟨scalarSection u p,scalar_right u r w p⟩

theorem surface_mul (p q : Test u) :
    surface u r w (OrderTest.times p q) = surface u r w p * surface u r w q :=
  (surface_limit u r w _).unique fun h => (surface_limit u r w p h).mul (surface_limit u r w q h)

theorem surface_conj (p : Test u) :
    surface u r w (OrderTest.adj p) = HalfFock.adj (surface u r w p) :=
  (surface_limit u r w _).unique fun h =>
    Complex.continuous_conj.continuousAt.tendsto.comp (surface_limit u r w p h)

theorem surface_order {p : Test u} (hp : OrderTest.Pointwise p) (h : R) :
    OrderTest.Nonneg ((surface u r w p).val h) :=
  Half.Classification.Ray.nonneg_limit (surface_limit u r w p h) fun _ => hp _

theorem surface_theta (p : Test u) : surface u r w (theta u p) = (w:ℂ) • surface u r w p := by
  refine (surface_limit u r w _).unique ?_
  intro h
  simp only [theta_val,curve_theta]
  exact (surface_limit u r w p h).const_smul (w:ℂ)

theorem surface_insert {a : L} (ha : Stationary.Admits u a) (p : Test u) :
    surface u r w (Weight.insert (old u ha) p) =
      Stationary.surface u r (Weight.insert ha (start _)) * surface u r w p := by
  rw [← surface_old u r w,← surface_mul]
  apply congrArg (surface u r w)
  apply Subtype.ext
  rw [insert_val,insert_start]
  exact (waveMul_atom _ _).symm

theorem surface_low {a : L} (ha : Low a) (p : Test u) :
    surface u r w (Weight.insert (low u ha) p) = 0 := by
  rw [surface_insert u r w (Stationary.low u ha),Stationary.surface_low u r ha,zero_mul]

theorem surface_clock (f : R) (p : Test u) :
    surface u r w (Weight.insert (clock u f) p) =
      HalfFock.field f * surface u r w p := by
  rw [surface_insert u r w (Stationary.clock u f),
    Stationary.surface_clock u r (Stationary.clock u f) rfl,Stationary.surface_start,mul_one]

theorem surface_energy (f : R) (p : Test u) :
    surface u r w (Weight.insert (energy u f) p) = 0 := by
  rw [surface_insert u r w (Stationary.energy u f),
    Stationary.surface_energy u r (Stationary.energy u f) rfl,zero_mul]

#print axioms old_limit
#print axioms surface_limit
#print axioms surface_theta
#print axioms surface_order
#print axioms scalar_right
#print axioms surface_energy
end ADM.Quantum.GravStationary
