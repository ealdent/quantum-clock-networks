import TorusConeLeg

/-! # Supported matrix coefficients for all lattice triangles in the cone -/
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

open LatticeChart (Coord Input Inside)
open LatticeTT (projected)
open EinsteinVertex (norm₁ norm₂ norm₃)
variable {S : Finset Site} {s c r : ℝ} {p q k : LatticeTT.Lattice}

/-- Forward rays with three disjoint frequency bands. The third wave in the
closed triple has the opposite sign from the third forward ray. -/
structure Triangle (L : ℝ) where
  a : Ray
  b : Ray
  fwd : Forward (a.val+b.val)
  x : freq a.val ∈ Set.Ioo (L*(5/2)) (L*(7/2))
  y : freq b.val ∈ Set.Ioo (L*(7/2)) (L*(9/2))
  z : freq (a.val+b.val) ∈ Set.Ioo (L*(9/2)) (L*(11/2))
  large : projVertex a.val b.val < -(8*L^2)

def growth (r unit : ℝ) := Real.exp r^2 / (6 * (6 * Real.exp r^2 / unit^2)^3)

theorem growth_pos (r unit : ℝ) (hu : 0 < unit) : 0 < growth r unit := by
  unfold growth
  positivity

private theorem extract_growth (b : ScaleTT.Frame) {L X : ℝ} (hL : 0 < L)
    (he : X < -(8*L^2)) {M : ℂ}
    (hb : ‖Complex.ofReal (-(Real.exp r/8) * X)‖^2 ≤ 6*(slope b r * L)^3 * ‖M‖^2) :
    growth r b.unit * L ≤ ‖M‖^2 := by
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs] at hb
  have ha := Real.exp_pos r
  have hu := b.positive
  have hx : Real.exp r * L^2 ≤ -(Real.exp r/8)*X := by
    linarith only [mul_lt_mul_of_pos_left he ha]
  have hs := (pow_le_pow_left₀ (by positivity) hx 2).trans hb
  have hp : 0 < 6*(slope b r * L)^3 := by unfold slope; positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  refine le_trans ?_ hs
  apply le_of_eq
  unfold growth slope
  field_simp

variable {L : ℝ} (T : Triangle L)

def Triangle.d : Ray := ⟨T.a.val+T.b.val,T.fwd⟩

def Triangle.sites : Finset Site :=
  ({T.a,T.b,T.d} : Finset Ray) ×ˢ Finset.univ

def Triangle.Occupied (μ : ScaleTT.Occ S) : Prop :=
  ∃ i j k : ScaleTT.Mode S, μ = ↑[i,j,k] ∧
    i.1.val.1.val = T.a.val ∧ j.1.val.1.val = T.b.val ∧ k.1.val.1.val = T.d.val

variable (hS : T.sites ⊆ S)
include hS in
theorem Triangle.ha (i : Fin 2) : (T.a,i) ∈ S := hS (by simp [Triangle.sites])
include hS in
theorem Triangle.hb (i : Fin 2) : (T.b,i) ∈ S := hS (by simp [Triangle.sites])
include hS in
theorem Triangle.hd (i : Fin 2) : (T.d,i) ∈ S := hS (by simp [Triangle.sites])

def Triangle.X : Coord S :=
  ScaleTT.rayCosine T.a (T.ha hS) (projectTT T.a.val A₁)
def Triangle.Y : Coord S :=
  ScaleTT.rayCosine T.b (T.hb hS) (projectTT T.b.val A₂)
def Triangle.Z : Coord S :=
  ScaleTT.rayCosine T.d (T.hd hS) (projectTT (-T.d.val) A₃)

variable (b : ScaleTT.Frame) (u : LatticeChart.Chart S s c)

theorem Triangle.contraction (h : Inside s u.t ((r,0,0) : Input S)) (hw : Matched b r S) :
    coupled (fun μ => ScaleTT.matrix b u r μ 0) (b.metricDirection (T.X hS))
      (b.metricDirection (T.Y hS)) (b.metricDirection (T.Z hS)) =
      Complex.ofReal (-(Real.exp r / 8) * projVertex T.a.val T.b.val) := by
  have hp := forward_ne T.a.property
  have hq := forward_ne T.b.property
  have hk := neg_ne_zero.mpr (forward_ne T.d.property)
  unfold projVertex
  apply exact_matrix b u h (add_neg_cancel _) hp hq hk
  · exact realize_cos T.a (T.ha hS) (projected hp (tt₁ 1).1) (fun i => hw _ (T.ha hS i))
  · exact realize_cos T.b (T.hb hS) (projected hq (tt₂ 1).1) (fun i => hw _ (T.hb hS i))
  · rw [ScaleTT.cosine_reflect,LatticeTT.frequency_neg]
    exact realize_cos T.d (T.hd hS) (show TT T.d.val (projectTT (-T.d.val) A₃) by simpa only [neg_neg] using (projected hk (tt₃ 1).1).reverse) (fun i => hw _ (T.hd hS i))

include hS in
theorem Triangle.entry (hL : 0 < L) (h : Inside s u.t ((r,0,0) : Input S)) (hw : Matched b r S) :
    ∃ μ : ScaleTT.Occ S, T.Occupied μ ∧ growth r b.unit * L ≤ ‖ScaleTT.matrix b u r μ 0‖^2 := by
  have hp := forward_ne T.a.property
  have hq := forward_ne T.b.property
  have hk := neg_ne_zero.mpr (forward_ne T.d.property)
  have hx := ray_norm b T.a (T.ha hS) (projected hp (tt₁ 1).1)
    (proj_bound hp (tt₁ 1).1 norm₁) hw (L:=L) (by linarith [T.x.2])
  have hy := ray_norm b T.b (T.hb hS) (projected hq (tt₂ 1).1)
    (proj_bound hq (tt₂ 1).1 norm₂) hw (L:=L) (by linarith [T.y.2])
  have hz := ray_norm b T.d (T.hd hS) (show TT T.d.val (projectTT (-T.d.val) A₃) by simpa only [neg_neg] using (projected hk (tt₃ 1).1).reverse)
    (proj_bound hk (tt₃ 1).1 norm₃) hw (L:=L) (by change freq (T.a.val + T.b.val) ≤ _; linarith [T.z.2])
  have hd := T.contraction hS b u h hw
  have hne : projVertex T.a.val T.b.val ≠ 0 :=
    (T.large.trans (by linarith [sq_pos_of_pos hL])).ne
  have hv := hd.trans_ne (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (neg_ne_zero.mpr (by positivity)) hne))
  obtain ⟨i,j,k,hi,hj,hl,hm⟩ := supported_sq _ _ _ _ hx hy hz hv
  unfold Triangle.X Triangle.Y Triangle.Z at hd
  rw [hd] at hm
  exact ⟨_,⟨i,j,k,rfl,ray_support b T.a (T.ha hS) _ _ hi,ray_support b T.b (T.hb hS) _ _ hj,
    ray_support b T.d (T.hd hS) _ _ hl⟩,extract_growth b hL T.large hm⟩

#print axioms Triangle.contraction
#print axioms Triangle.entry

end ADM.Quantum.TorusCone
