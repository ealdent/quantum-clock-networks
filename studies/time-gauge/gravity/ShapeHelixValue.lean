import ShapeHelixConnection
import ChernFamilyMetric

/-! The tested longitudinal Chern momentum is a nonzero *constant* on
the helical family, even for smearings depending on all three coordinates. -/
noncomputable section
namespace ADM.Quantum.ShapeTime.Helix
open TorusSpace Wheeler ADM.Chern
open ADM.Quantum.Chern.Family
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2048

variable {S : Type} [CommRing S] [Algebra ℝ S] {D : Chart S} (m : Metric D)

theorem helix_value (a x y f : S)
    (ha : ∀ i, D.d i a = 0)
    (dx : ∀ i, D.d i x = if i = 0 then -y else 0)
    (dy : ∀ i, D.d i y = if i = 0 then x else 0)
    (hq : m.q = block a x y) (hb : m.b = block a (-x) (-y))
    (hg : m.G = levi D m.q m.b) :
    2 * response D m.G (m.change (long f)) = -(a * (x^2+y^2)) * f := by
  have h := levi_block D a x y 1 ha (by simpa using dx) (by simpa using dy)
  simp only [mul_one] at h
  rw [hq,hb,h] at hg
  obtain ⟨u,v,w,j,k,e⟩ := connection m a x y _ _ _ _ _ f hq hb hg
  have hs (i : I) : D.d i (half S * y) = if i = 0 then half S * x else 0 := by
    simp only [Derivation.leibniz,smul_eq_mul,d_half,dy]
    split <;> ring
  have ht (i : I) : D.d i (half S * x) = if i = 0 then -(half S * y) else 0 := by
    simp only [Derivation.leibniz,smul_eq_mul,d_half,dx]
    split <;> ring
  have hr (i : I) : D.d i (half S * (x^2+y^2)) = 0 := by
    simp only [sq,Derivation.leibniz,map_add,smul_eq_mul,d_half,dx,dy]
    split <;> ring
  rw [e,hg,contraction D _ _ _ _ _ _ _ _ _ _ ha hs ht hr]
  calc
    _ = (2 * half S)^2 * (-(a * (x^2+y^2)) * f) := by ring
    _ = _ := by rw [two_half,one_pow,one_mul]

local notation "κ" => algebraMap ℝ R

theorem spiral (a b : ℝ) (ha : 0 < a) (h : a^2-b^2=1) (φ : R) :
    ∃ z : Q, phi z = φ ∧ (g z).q = block (κ a) (X b) (Y b 1) ∧
      ∀ f : R, 2 * response chart (g z).G ((g z).change (long f)) =
        -(κ (a*b^2)) * f := by
  have he : (1:ℝ)^2 = 1 := one_pow _
  let z := config (block (κ a) (X b) (Y b 1)) φ (admissible_block ha h he)
  have hq : (g z).q = block (κ a) (X b) (Y b 1) := rfl
  have hi : act (block (κ a) (-(X b)) (-(Y b 1))) (g z).q = delta :=
    inverse_block (helical_det h he)
  have hb : (g z).b = block (κ a) (-(X b)) (-(Y b 1)) := by
    rw [← delta_act (g z).b, ← hi, act_assoc, (g z).reverse, act_delta]
  have dx (i : I) : chart.d i (X b) = if i = 0 then -(Y b 1) else 0 := by
    simp only [X,Y,map_one,one_mul,Derivation.leibniz,smul_eq_mul,
      Derivation.map_algebraMap,d_cs,mul_zero,add_zero]
    split <;> ring
  have dy (i : I) : chart.d i (Y b 1) = if i = 0 then X b else 0 := by
    simp only [X,Y,map_one,one_mul,Derivation.leibniz,smul_eq_mul,
      Derivation.map_algebraMap,d_sn,mul_zero,add_zero]
    split <;> ring
  refine ⟨z,rfl,hq,fun f => ?_⟩
  rw [helix_value (g z) _ _ _ f (fun i => d_const chart i a) dx dy hq hb rfl,
    radius b he,map_mul]
  rfl

#print axioms helix_value
#print axioms spiral
end ADM.Quantum.ShapeTime.Helix
