import EinsteinRotatedScale

/-! A uniform lower bound after projection to the project's fixed real
polarization basis. The polarization choice may depend on the triangle. -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Rotate
open TorusSpace Filter Finset
open LatticeTT EinsteinVertex
open Flow.DeSitter Flow.DeSitter.Torus
open TensorForm (Ray Forward forward_ne)
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 850000

variable {O : Frame} {s : ℝ} {a b d : Ray}

theorem tilted_vertex (hab : a.val + b.val = d.val)
    (ha : Scales O s (k₁ 1) a.val) (hb : Scales O s (k₂ 1) b.val)
    (hd : Scales O s (k₃ 1) (-d.val)) :
    vertex (tensor a.val (rot O A₁) (Real.pi/2))
      (tensor b.val (rot O A₂) (Real.pi/2))
      (tensor (-d.val) (rot O A₃) (Real.pi/2)) = 697/100 * s^2 := by
  have h : a.val + b.val + -d.val = 0 := by rw [hab,add_neg_cancel]
  rw [vertex_closed h (forward_ne a.property) (forward_ne b.property)
    (neg_ne_zero.mpr (forward_ne d.property)), angular_rot ha hb hd, angular_triangle,
    Real.sin_add_pi_div_two, add_halves, Real.cos_pi]
  ring

theorem choose_scaled (hs : 0 < s) (hab : a.val + b.val = d.val)
    (ha : Scales O s (k₁ 1) a.val) (hb : Scales O s (k₂ 1) b.val)
    (hd : Scales O s (k₃ 1) (-d.val)) :
    ∃ g : Triad, g.a.1 = a ∧ g.b.1 = b ∧ g.d.1 = d ∧
      siteK g.a = 3*s ∧ siteK g.b = 4*s ∧ siteK g.d = 5*s ∧
      (697/100*s^2)^2 ≤ 8*V g ^ 2 := by
  have ka : LatticeTT.freq a.val = 3*s := by rw [ha.freq hs.le, freq₁, Nat.cast_one]; ring
  have kb : LatticeTT.freq b.val = 4*s := by rw [hb.freq hs.le, freq₂, Nat.cast_one]; ring
  have kd : LatticeTT.freq d.val = 5*s := by
    rw [← frequency_neg, hd.freq hs.le, freq₃, Nat.cast_one]; ring
  have ab' : a ≠ b := by intro e; rw [e, kb] at ka; linarith
  have ad' : a ≠ d := by intro e; rw [e, kd] at ka; linarith
  have bd' : b ≠ d := by intro e; rw [e, kd] at kb; linarith
  obtain ⟨i,j,l,h⟩ := projection_three (forward_ne a.property) (forward_ne b.property)
    (neg_ne_zero.mpr (forward_ne d.property)) (ha.tt (tt₁ 1)) (hb.tt (tt₂ 1)) (hd.tt (tt₃ 1))
    ((rot_pair O A₁ A₁).trans norm₁) ((rot_pair O A₂ A₂).trans norm₂)
    ((rot_pair O A₃ A₃).trans norm₃) (Real.pi/2) (Real.pi/2) (Real.pi/2)
  rw [tilted_vertex hab ha hb hd, reflect_cos] at h
  exact ⟨⟨(a,i),(b,j),(d,l),ab',ad',bd',hab⟩,rfl,rfl,rfl,ka,kb,kd,h⟩

#print axioms tilted_vertex
#print axioms choose_scaled
end ADM.Quantum.HJ.TensorCubic.Rotate
