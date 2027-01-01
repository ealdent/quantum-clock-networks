import TorusConeMixed

/-! # The mixed cubic of the actual scale Hamiltonian in the affine chart -/
noncomputable section
namespace ADM.Quantum.TorusCone
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open LatticeTT (freq TT tensor pol projectTT)
open TensorForm (Ray Forward forward_ne)
open ScaleTT (waveTrace waveMomentum)
open LatticeReduced (kineticCubic curvatureCubic dual stiffness)
open EinsteinVertex (vertex angular k₁ k₂ k₃ A₁ A₂ A₃ tt₁ tt₂ tt₃)
open scoped Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000

open LatticeLift (packT rate_pair pair_rate sym_plus)
open LatticeChart (Coord field field_add field_scale)
variable {S : Finset Site} {s c r : ℝ} {p q k : LatticeTT.Lattice}

variable {b : ScaleTT.Frame} {x y z : Coord S} {U V W : Packet}

structure Realizes (b : ScaleTT.Frame) (r : ℝ) (x : Coord S) (U : Packet) : Prop where
  sym : Sym U.1
  base : field x = U.1
  mom : dual r (field (waveMomentum b x)) = U.2.1
  stiff : stiffness (packT U.1) = packT U.2.2

theorem Realizes.add (hx : Realizes b r x U) (hy : Realizes b r y V) :
    Realizes b r (x+y) (U+V) := by
  refine ⟨sym_plus hx.sym hy.sym,?_,?_,?_⟩
  · rw [field_add,hx.base,hy.base]; rfl
  · rw [map_add,field_add,dual,smul_add]
    exact congrArg₂ (· + ·) hx.mom hy.mom
  · simp only [Prod.fst_add,Prod.snd_add,map_add,hx.stiff,hy.stiff]

def value (b : ScaleTT.Frame) (r : ℝ) (x : Coord S) :=
  kineticCubic (field x) (dual r (field (waveMomentum b x))) + curvatureCubic (field x)

theorem Realizes.value_eq (hx : Realizes b r x U) : value b r x = tri U U U := by
  have he := LatticeReduced.curvature_change U.1
  rw [LatticeReduced.metricMixed_eq hx.sym (LatticeReduced.secondSym hx.sym),hx.stiff,
    LatticeLift.field_pair,EinsteinVertex.secondMetric,pair_rate,map_smul,
    smul_eq_mul,EinsteinVertex.cubic] at he
  rw [value,hx.base,hx.mom,kineticCubic,pair_add,map_add,tri]
  simp only [waveTrace]
  linear_combination he

theorem mixed_value {A B C : Tensor R} {a d e : ℝ}
    (hx : Realizes b r x (packet A a)) (hy : Realizes b r y (packet B d))
    (hz : Realizes b r z (packet C e)) :
    mix (value b r) x y z = vertex A B C + (a+d+e)^2/2 * waveTrace A B C := by
  rw [← six_packet (A:=A) (B:=B) (C:=C) hx.sym hy.sym hz.sym,
    ← mix_tri _ tri₁ tri₂ tri₃,mix,mix,
    ((hx.add hy).add hz).value_eq,(hx.add hy).value_eq,(hx.add hz).value_eq,
    (hy.add hz).value_eq,hx.value_eq,hy.value_eq,hz.value_eq]

theorem realize_cos (p : Ray) (h : ∀ i : Fin 2, (p,i) ∈ S) {A : Tensor ℝ} (ha : TT p.val A)
    (hw : ∀ i : Fin 2, b.width (p,i)^2 = Real.exp (2*r) * freq p.val / 2) :
    Realizes b r (ScaleTT.rayCosine p h A)
      (packet (tensor p.val A (Real.pi/2)) (freq p.val)) := by
  refine ⟨LatticeTT.tensor_sym _ ha.1 _,ScaleTT.field_rayCosine p h ha,?_,?_⟩
  · rw [ScaleTT.waveMomentum_cosine b _ _ _ _ hw,field_scale,ScaleTT.field_rayCosine p h ha,
      dual,smul_smul,Real.exp_neg,show (Real.exp (2*r))⁻¹ *
      (Real.exp (2*r) * freq p.val / 2) = freq p.val/2 by field_simp]
    rfl
  · simp only [packet,map_smul]
    rw [stiffness,HJ.background,HJ.curvature,HJ.hessianAt_label,LatticeTT.freq_sq,
      LatticeLift.packT_tensor]
    exact LatticeTT.potential_hessian _ ha _

/-- The affine matched coefficient for a closed triple of cosine modes. -/
def vertexMatched (p q k : LatticeTT.Lattice) (A B C : Tensor ℝ) : ℝ :=
  -(angular p q k A B C / 4) + (freq p + freq q + freq k)^2 / 8 * pair A (act B C)

theorem vertexMatched_eq {A B C : Tensor ℝ} (h : p+q+k = 0)
    (hp : p ≠ 0) (hq : q ≠ 0) (hk : k ≠ 0) :
    let X := tensor p A (Real.pi/2)
    let Y := tensor q B (Real.pi/2)
    let Z := tensor k C (Real.pi/2)
    vertex X Y Z + (freq p + freq q + freq k)^2 / 2 * waveTrace X Y Z =
      vertexMatched p q k A B C := by
  dsimp only
  rw [vertexMatched,EinsteinVertex.vertex_closed h hp hq hk,Real.sin_add_pi_div_two,
    add_halves,Real.cos_pi,ScaleTT.waveTrace_cosine,EinsteinVertex.mean_closed h hp hq hk,
    add_zero,add_zero,Real.sin_pi_div_two]
  ring

#print axioms Realizes.value_eq
#print axioms mixed_value
#print axioms realize_cos
#print axioms vertexMatched_eq

end ADM.Quantum.TorusCone
