import EinsteinCollinearKernel

/-! # All signed resonances and coinciding rays

The integral enforces one of four signed integer relations. When
any two momenta lie on a line the third must lie on it too, or the
integral already vanishes. -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset LatticeTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

namespace Collinear

def Related (p q r : Lattice) : Prop :=
  p + q + r = 0 ∨ p + q = r ∨ p + r = q ∨ q + r = p

variable {p q r : Lattice} {v : Vec ℝ} {A B C : Tensor ℝ}

theorem Related.cycle (h : Related p q r) : Related q r p := by
  rcases h with h|h|h|h
  · left; rw [add_comm _ p,← add_assoc,h]
  · exact .inr (.inr (.inl ((add_comm _ _).trans h)))
  · exact .inr (.inr (.inr ((add_comm _ _).trans h)))
  · exact .inr (.inl h)

theorem Related.swap (h : Related p q r) : Related p r q := by
  rcases h with h|h|h|h
  · left; rw [add_right_comm,h]
  · exact .inr (.inr (.inl h))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr ((add_comm _ _).trans h)))

theorem Related.first (h : Related p q r) : Related q p r := h.cycle.swap

theorem Along.refl (p : Lattice) : Along (direction p) p := ⟨1,(one_smul ℝ _).symm⟩

theorem Along.add (hp : Along v p) (hq : Along v q) : Along v (p+q) := by
  obtain ⟨s,hs⟩ := hp
  obtain ⟨t,ht⟩ := hq
  refine ⟨s+t,?_⟩
  rw [add_smul,← hs,← ht]
  funext i
  simp [direction]

theorem Along.neg (hp : Along v p) : Along v (-p) := by
  obtain ⟨s,hs⟩ := hp
  refine ⟨-s,?_⟩
  rw [neg_smul,← hs]
  funext i
  simp [direction]

theorem Along.sub (hp : Along v p) (hq : Along v q) : Along v (p-q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem Related.along (h : Related p q r) (hp : Along v p) (hq : Along v q) : Along v r := by
  rcases h with h|h|h|h
  · rw [show r = -(p+q) by exact eq_neg_of_add_eq_zero_right h]
    exact (hp.add hq).neg
  · rw [← h]
    exact hp.add hq
  · rw [show r = q-p by rw [← h]; abel]
    exact hq.sub hp
  · rw [show r = p-q by rw [← h]; abel]
    exact hp.sub hq

theorem ordered_off (h : ¬Related p q r) (A B C : Tensor ℝ) (a b c : ℝ) :
    ordered (tensor p A a) (tensor q B b) (tensor r C c) = 0 := by
  have h₀ : p+q+r ≠ 0 := fun e => h (.inl e)
  have h₁ : p+q-r ≠ 0 := fun e => h (.inr (.inl (sub_eq_zero.mp e)))
  have h₂ : p-q+r ≠ 0 := by
    rw [show p-q+r = p+r-q by abel]
    exact fun e => h (.inr (.inr (.inl (sub_eq_zero.mp e))))
  have h₃ : p-q-r ≠ 0 := by
    rw [show p-q-r = p-(q+r) by abel]
    exact fun e => h (.inr (.inr (.inr (sub_eq_zero.mp e).symm)))
  simp only [ordered_mode,mean_three,resonance,if_neg h₀,if_neg h₁,if_neg h₂,if_neg h₃,
    add_zero,zero_div,mul_zero]

theorem vertex_off (h : ¬Related p q r) (A B C : Tensor ℝ) (a b c : ℝ) :
    vertex (tensor p A a) (tensor q B b) (tensor r C c) = 0 := by
  rw [vertex,ordered_off h,ordered_off (show ¬Related p r q from fun t => h t.swap),
    ordered_off (show ¬Related q p r from fun t => h t.first),
    ordered_off (show ¬Related q r p from fun t => h t.cycle.cycle),
    ordered_off (show ¬Related r p q from fun t => h t.cycle),
    ordered_off (show ¬Related r q p from fun t => h t.first.cycle.cycle)]
  norm_num

theorem vertex_related {a b c : ℝ}
    (h : vertex (tensor p A a) (tensor q B b) (tensor r C c) ≠ 0) : Related p q r :=
  by_contra fun hn => h (vertex_off hn A B C a b c)

theorem vertex_two (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (ha : TT p A) (hb : TT q B) (hc : TT r C) (a b c : ℝ)
    (ep : Along v p) (eq : Along v q) :
    vertex (tensor p A a) (tensor q B b) (tensor r C c) = 0 := by
  by_cases h : Related p q r
  · exact vertex_zero ep eq (h.along ep eq) hp hq hr ha hb hc a b c
  · exact vertex_off h A B C a b c

theorem vertex_repeat (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (ha : TT p A) (hb : TT q B) (hc : TT r C) (a b c : ℝ)
    (e : p = q ∨ p = -q) :
    vertex (tensor p A a) (tensor q B b) (tensor r C c) = 0 := by
  apply vertex_two hp hq hr ha hb hc a b c (Along.refl p)
  rcases e with e|e
  · rw [e]; exact Along.refl q
  · rw [show q = -p by rw [e,neg_neg]]
    exact (Along.refl p).neg

theorem mixed_two (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (ha : TT p A) (hb : TT q B) (hc : TT r C) (a b c s : ℝ)
    (ep : Along v p) (eq : Along v q) :
    Tendsto (mixed s (tensor p A a) (tensor q B b) (tensor r C c)) (𝓝[≠] 0) (𝓝 0) := by
  simpa only [vertex_two hp hq hr ha hb hc a b c ep eq,mul_zero] using
    mixed_limit (PhysicalTT.mode ha a) (PhysicalTT.mode hb b) (PhysicalTT.mode hc c) s

#print axioms vertex_off
#print axioms vertex_related
#print axioms vertex_two
#print axioms vertex_repeat
#print axioms mixed_two
end Collinear
end ADM.Quantum.EinsteinVertex
