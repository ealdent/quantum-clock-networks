import HorizontalGaugeMixed

/-! # Euclidean jets of bounded polynomial tests

A quotient is invariant if numerator and denominator have a common
bounded logarithmic rate. Its denominator can have infimum zero.
The invariant quantities themselves can be unbounded. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic
namespace Bounded

structure Tests (Ω : Type) where
  ok : (Ω → ℝ) → (Ω → ℝ) → Prop
  number : ∀ k : ℝ, ok (fun _ => k) 0
  add : ∀ {a b c d}, ok a b → ok c d → ok (a+c) (b+d)
  mul : ∀ {a b c d}, ok a b → ok c d → ok (a*c) (b*c+a*d)
  bound : ∀ {a b}, ok a b → ∃ K : ℝ, ∀ z, |a z| ≤ K

variable {Ω : Type} {R : Tests Ω} {u v a b : Ω → ℝ}

theorem Tests.change (ha : R.ok u a) (hu : ∀ z, u z = v z) (hb : ∀ z, a z = b z) :
    R.ok v b := funext hu ▸ funext hb ▸ ha

theorem Tests.scale (c : ℝ) (ha : R.ok u a) :
    R.ok (fun z => c*u z) (fun z => c*a z) :=
  Tests.change (R.mul (R.number c) ha) (fun _ => rfl) (fun z => by simp)

theorem Tests.sub (hu : R.ok u a) (hv : R.ok v b) :
    R.ok (u-v) (a-b) :=
  Tests.change (R.add hu (scale (-1) hv))
    (fun z => by simp [sub_eq_add_neg]) (fun z => by simp [sub_eq_add_neg])

def Flat (R : Tests Ω) (u : Ω → ℝ) : Prop :=
  ∃ q r : Ω → ℝ, (∀ z, 0 < q z) ∧ (∃ K : ℝ, ∀ z, |r z| ≤ K) ∧
    R.ok q (r*q) ∧ R.ok (u*q) (r*(u*q))

namespace Flat

theorem of_zero (h : R.ok u 0) : Flat R u := by
  refine ⟨1,0,fun _ => zero_lt_one,⟨0,fun z => by simp⟩,?_,?_⟩
  · rw [zero_mul]
    exact R.number 1
  · rwa [zero_mul,mul_one]

theorem number (t : ℝ) : Flat R (fun _ => t) := of_zero (R.number t)

theorem combine {a b c d : Ω → ℝ} (h : R.ok a (c*a)) (g : R.ok b (d*b)) :
    R.ok (a*b) ((c+d)*(a*b)) := by
  convert R.mul h g using 1
  ring

private theorem add_bound {a b : Ω → ℝ} (ha : ∃ K, ∀ z, |a z| ≤ K)
    (hb : ∃ K, ∀ z, |b z| ≤ K) : ∃ K, ∀ z, |(a+b) z| ≤ K := by
  obtain ⟨c,hc⟩ := ha
  obtain ⟨d,hd⟩ := hb
  exact ⟨c+d,fun z => (abs_add_le _ _).trans (add_le_add (hc z) (hd z))⟩

theorem add (h : Flat R u) (g : Flat R v) : Flat R (u+v) := by
  obtain ⟨q,r,hq,hr,h1,h2⟩ := h
  obtain ⟨p,s,hp,hs,g1,g2⟩ := g
  refine ⟨q*p,r+s,fun z => mul_pos (hq z) (hp z),add_bound hr hs,combine h1 g1,?_⟩
  convert R.add (combine h2 g1) (combine h1 g2) using 1 <;> ring

theorem mul (h : Flat R u) (g : Flat R v) : Flat R (u*v) := by
  obtain ⟨q,r,hq,hr,h1,h2⟩ := h
  obtain ⟨p,s,hp,hs,g1,g2⟩ := g
  refine ⟨q*p,r+s,fun z => mul_pos (hq z) (hp z),add_bound hr hs,combine h1 g1,?_⟩
  convert combine h2 g2 using 1 <;> ring

theorem sub (h : Flat R u) (g : Flat R v) : Flat R (u-v) := by
  have hh := h.add ((number (-1)).mul g)
  rwa [show (fun _ : Ω => (-1:ℝ)) = -1 from rfl,neg_one_mul,← sub_eq_add_neg] at hh

theorem div (h : Flat R u) (g : Flat R v) (hv : ∀ z, 0 < v z) : Flat R (u/v) := by
  obtain ⟨q,r,hq,hr,h1,h2⟩ := h
  obtain ⟨p,s,hp,hs,g1,g2⟩ := g
  refine ⟨q*(v*p),r+s,fun z => mul_pos (hq z) (mul_pos (hv z) (hp z)),
    add_bound hr hs,combine h1 g2,?_⟩
  rw [show u/v*(q*(v*p)) = u*q*p by
    funext z
    simp only [Pi.mul_apply,Pi.div_apply]
    field_simp [(hv z).ne']]
  exact combine h2 g1

theorem built {x : V} {f : Data → Data → ℝ} (hf : Built x f)
    {U B : Ω → Data} (hu : ∀ y, Flat R (fun z => U z y - U z x))
    (hb : ∀ y, Flat R (fun z => B z y)) :
    Flat R (fun z => f (U z) (B z)) := by
  obtain ⟨p,hp⟩ := hf
  simp_rw [←hp]
  clear hp
  induction p with
  | number c => exact number c
  | delta y => exact hu y
  | base y => exact hb y
  | plus p q ha hb' => exact ha.add hb'
  | times p q ha hb' => exact ha.mul hb'

end Flat
#print axioms Flat.built
#print axioms Flat.div
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal
