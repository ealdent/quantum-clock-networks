import GowdyOrbitFourierShift

/-!
# Translation orbits of periodic Gowdy profiles

A single angle controls all positive frequencies. The normalized cosine
and sine coordinates recover the translated profile up to its constant
mode. With the mean supplied, they recover the exact translate.
-/
noncomputable section
namespace ADM.Gowdy.OrbitFourier
open Real Cauchy UV
set_option maxHeartbeats 660000
variable {u v : ℝ → ℝ}

/-- The common-angle relation for the coordinates in the order used by
`Weyl.Label.rot`. -/
def Rotates (u v : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∀ i : ℕ,
    (coordinates v).1 i =
      cos (freq i * δ) * (coordinates u).1 i + sin (freq i * δ) * (coordinates u).2 i ∧
    (coordinates v).2 i =
      -sin (freq i * δ) * (coordinates u).1 i + cos (freq i * δ) * (coordinates u).2 i

theorem fixed_iff (hu : Continuous u) (pu : Function.Periodic u (2*π))
    (hv : Continuous v) (pv : Function.Periodic v (2*π)) (δ c : ℝ) :
    mean v = mean u + c ∧ Rotates u v δ ↔ ∀ x, v x = u (x+δ) + c := by
  constructor
  · rintro ⟨hm,hr⟩
    have hs : Continuous (fun x => u (x+δ) + c) := by fun_prop
    have ps : Function.Periodic (fun x => u (x+δ) + c) (2*π) :=
      fun x => congrArg (· + c) (pu.add_const δ x)
    have he : v = (fun x => u (x+δ) + c) := by
      refine determine hv pv hs ps (hm.trans (mean_shift hu pu δ c).symm) ?_
      intro i
      have hd := coordinates_shift hu pu δ c i
      exact ⟨(hr i).1.trans hd.1.symm,(hr i).2.trans hd.2.symm⟩
    exact congrFun he
  · intro h
    rw [show v = (fun x => u (x+δ) + c) from funext h]
    exact ⟨mean_shift hu pu δ c,coordinates_shift hu pu δ c⟩

/-- The missing constant is uniquely forced by the two means. -/
theorem recover (hu : Continuous u) (pu : Function.Periodic u (2*π))
    (hv : Continuous v) (pv : Function.Periodic v (2*π)) {δ : ℝ} (hr : Rotates u v δ) :
    ∀ x, v x = u (x+δ) + (mean v - mean u) :=
  (fixed_iff hu pu hv pv δ _).mp ⟨(add_sub_cancel _ _).symm,hr⟩

theorem rotates_iff (hu : Continuous u) (pu : Function.Periodic u (2*π))
    (hv : Continuous v) (pv : Function.Periodic v (2*π)) (δ : ℝ) :
    Rotates u v δ ↔ ∃ c : ℝ, ∀ x, v x = u (x+δ) + c := by
  constructor
  · exact fun hr => ⟨_,recover hu pu hv pv hr⟩
  · rintro ⟨c,h⟩
    exact ((fixed_iff hu pu hv pv δ c).mpr h).2

/-- The common-angle orbits of all positive modes are exactly translates
modulo an additive constant. -/
theorem orbit_iff (hu : Continuous u) (pu : Function.Periodic u (2*π))
    (hv : Continuous v) (pv : Function.Periodic v (2*π)) :
    (∃ δ : ℝ, ∀ i : ℕ,
      (coordinates v).1 i =
        cos (freq i * δ) * (coordinates u).1 i + sin (freq i * δ) * (coordinates u).2 i ∧
      (coordinates v).2 i =
        -sin (freq i * δ) * (coordinates u).1 i + cos (freq i * δ) * (coordinates u).2 i) ↔
    ∃ δ c : ℝ, ∀ x, v x = u (x+δ) + c :=
  exists_congr (rotates_iff hu pu hv pv)

/-- Including the zero mode removes the additive-constant ambiguity. -/
theorem mean_orbit_iff (hu : Continuous u) (pu : Function.Periodic u (2*π))
    (hv : Continuous v) (pv : Function.Periodic v (2*π)) :
    mean v = mean u ∧ (∃ δ : ℝ, Rotates u v δ) ↔ ∃ δ : ℝ, ∀ x, v x = u (x+δ) := by
  constructor
  · rintro ⟨hm,δ,hr⟩
    exact ⟨δ,fun x => by simpa only [hm,sub_self,add_zero] using recover hu pu hv pv hr x⟩
  · rintro ⟨δ,h⟩
    have he := (fixed_iff hu pu hv pv δ 0).mpr (by simpa only [add_zero] using h)
    exact ⟨he.1.trans (add_zero _),δ,he.2⟩

#print axioms Rotates
#print axioms fixed_iff
#print axioms recover
#print axioms rotates_iff
#print axioms orbit_iff
#print axioms mean_orbit_iff

end ADM.Gowdy.OrbitFourier
