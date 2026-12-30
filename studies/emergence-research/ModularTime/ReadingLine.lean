import ModularTime.RayCoordinates

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

def ready (f : ℝ → ℂ) := Measurable f ∧ LocallyIntegrable f volume ∧ reading f
def after (f g : ℝ → ℂ) (s : ℝ) :=
  (dot f g)⁻¹ = 1 + s * Complex.I

variable {f g k : ℝ → ℂ} {p q : Coordinate} {s t : ℝ}

theorem realized (p : Coordinate) : ready (wave p) :=
  ⟨by unfold wave; fun_prop, (show Continuous (wave p) by unfold wave; fun_prop).locallyIntegrable,
    realizes p⟩

theorem coords (u : ready f) : ∃! p, f =ᵐ[line] wave p := by
  obtain ⟨a,v⟩ := label u.1 u.2.1 u.2.2
  exact ⟨a,v,fun b w => unique (w.symm.trans v)⟩

theorem timed (u : f =ᵐ[line] wave p) (v : g =ᵐ[line] wave q) :
    after f g s ↔ p.a = q.a ∧ q.t = p.t + p.a^2 * s := by
  have d : (dot f g)⁻¹ = inverse p q := by
    unfold inverse dot
    congr 1
    apply integral_congr_ae
    filter_upwards [u,v] with x l r
    rw [l,r]
  rw [after,d,Complex.ext_iff]
  simp only [Complex.add_re,Complex.one_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,
    add_zero,Complex.add_im,Complex.one_im,Complex.mul_I_im,Complex.ofReal_re,zero_add,
    equal_scale,elapsed]
  apply and_congr_right
  intro h
  rw [← h,div_eq_iff (mul_pos p.pos p.pos).ne']
  constructor <;> intro k <;> linarith

/-- A successor is determined by the overlap alone. Every signed real
interval occurs, and any two realizations agree almost everywhere. -/
theorem clock (u : ready f) (s : ℝ) :
    ∃ g, ready g ∧ after f g s ∧ ∀ k, ready k → after f k s → k =ᵐ[line] g := by
  obtain ⟨p,v,_⟩ := coords u
  let q := Coordinate.mk p.a (p.t+p.a^2*s) p.pos
  refine ⟨wave q,realized q,(timed v (Filter.EventuallyEq.rfl (f := wave q))).mpr ⟨rfl,rfl⟩,?_⟩
  intro k a b
  obtain ⟨r,w,_⟩ := coords a
  obtain ⟨m,n⟩ := (timed v w).mp b
  have e : r = q := by
    cases r
    dsimp [q] at *
    congr 1
    exact m.symm
  rwa [← e]

theorem addition (u : ready f) (v : ready g) (w : ready k)
    (a : after f g s) (b : after g k t) : after f k (s+t) := by
  obtain ⟨p,l,_⟩ := coords u
  obtain ⟨q,m,_⟩ := coords v
  obtain ⟨r,n,_⟩ := coords w
  obtain ⟨c,d⟩ := (timed l m).mp a
  obtain ⟨e,h⟩ := (timed m n).mp b
  refine (timed l n).mpr ⟨c.trans e,?_⟩
  rw [h,d,← c]
  ring

end ModularTime.RayModel
end
