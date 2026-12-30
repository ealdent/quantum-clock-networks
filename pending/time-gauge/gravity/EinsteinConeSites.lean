import EinsteinConeProjection
import TensorCubicVertex

/-! # Physical tensor triads in disjoint frequency bands -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Shell
open TorusSpace LatticeTT EinsteinVertex Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 400000
open Flow.DeSitter.Torus
open TensorForm (Forward forward_ne Ray)

/-- Three disjoint radial bands and one large, canonically normalized vertex. -/
structure Good (L : ℝ) (g : Triad) : Prop where
  x : siteK g.a ∈ Set.Ioo (L * (5/2)) (L * (7/2))
  y : siteK g.b ∈ Set.Ioo (L * (7/2)) (L * (9/2))
  z : siteK g.d ∈ Set.Ioo (L * (9/2)) (L * (11/2))
  bound : L^2 ≤ |V g|

private theorem band {L a b K : ℝ} (hL : 0 < L) (h : L⁻¹ * K ∈ Set.Ioo a b) :
    K ∈ Set.Ioo (L*a) (L*b) :=
  ⟨(lt_inv_mul_iff₀ hL).mp h.1, (inv_mul_lt_iff₀ hL).mp h.2⟩

private theorem vertex_bound {L a b : ℝ} (hL : 0 < L)
    (ha : L⁻¹ ^ 2 * a < -16) (hb : (a / 4)^2 ≤ 8 * b ^ 2) : L^2 ≤ |b| := by
  rw [inv_pow,inv_mul_lt_iff₀ (sq_pos_of_pos hL)] at ha
  have sq : (4 * L^2)^2 ≤ (a / 4)^2 := by
    rw [← neg_sq (a / 4)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs]
  linarith [sq_nonneg b]

private def coefficient (p q : LatticeTT.Lattice) (i j k : Fin 2) :=
  vertex (tensor p (pol p i) (Real.pi/2)) (tensor q (pol q j) (Real.pi/2))
    (tensor (p+q) (pol (p+q) k) (Real.pi/2))

private theorem select_coefficient {L : ℝ} (hL : 0 < L) {p q : LatticeTT.Lattice}
    (hp : Forward p) (hq : Forward q) (hd : Forward (p+q)) (h : Near L⁻¹ p q) :
    ∃ i j k, L^2 ≤ |coefficient p q i j k| := by
  obtain ⟨i,j,k,hk⟩ := channel_exists (forward_ne hp) (forward_ne hq) (forward_ne hd)
  refine ⟨i,j,k,vertex_bound hL h.bound ?_⟩
  rw [reflect_cos (p+q) k] at hk
  exact hk

private theorem vertex_coefficient (g : Triad) :
    V g = coefficient g.a.1.val g.b.1.val g.a.2 g.b.2 g.d.2 := by
  rw [coefficient,g.sum]
  rfl

private theorem diff_ray {p q : LatticeTT.Lattice} (hp : Forward p) (hq : Forward q)
    (h : freq p < freq q) : (⟨p,hp⟩ : Ray) ≠ ⟨q,hq⟩ := by
  intro e
  have h' : p = q := congrArg Subtype.val e
  exact h.ne (congrArg freq h')

private def assemble {p q : LatticeTT.Lattice} (hp : Forward p) (hq : Forward q)
    (hd : Forward (p+q)) (hxy : freq p < freq q) (hyz : freq q < freq (p+q))
    (i j k : Fin 2) : Triad where
  a := (⟨p,hp⟩,i)
  b := (⟨q,hq⟩,j)
  d := (⟨p+q,hd⟩,k)
  ab := diff_ray hp hq hxy
  ad := diff_ray hp hd (hxy.trans hyz)
  bd := diff_ray hq hd hyz
  sum := rfl

theorem select {L : ℝ} (hL : 0 < L) {p q : LatticeTT.Lattice}
    (hp : Forward p) (hq : Forward q) (hd : Forward (p+q)) (h : Near L⁻¹ p q) :
    ∃ g : Triad, g.a.1.val = p ∧ g.b.1.val = q ∧ Good L g := by
  have hx := band hL h.left
  have hy := band hL h.right
  have hz := band hL h.total
  have hxy := hx.2.trans hy.1
  have hyz := hy.2.trans hz.1
  obtain ⟨i,j,k,hk⟩ := select_coefficient hL hp hq hd h
  let g := assemble hp hq hd hxy hyz i j k
  refine ⟨g,rfl,rfl,?_,?_,?_,?_⟩
  · simp only [g,assemble,siteK,TensorForm.K,idx]
    exact hx
  · simp only [g,assemble,siteK,TensorForm.K,idx]
    exact hy
  · simp only [g,assemble,siteK,TensorForm.K,idx]
    exact hz
  · rw [vertex_coefficient]
    simp only [g,assemble]
    exact hk

/-- The unordered support identifies the two input sites. Polarization
choices may vary arbitrarily with the lattice pair. -/
theorem Good.recover {L : ℝ} {g h : Triad} (a : Good L g) (b : Good L h)
    (he : g.support = h.support) : g.a = h.a ∧ g.b = h.b := by
  have inc (x : Site) (hx : x ∈ g.support) : x = h.a ∨ x = h.b ∨ x = h.d := by
    rw [he] at hx
    simpa [Triad.support] using hx
  constructor
  · rcases inc g.a (by simp [Triad.support]) with e | e | e
    · exact e
    · exact ((a.x.2.trans b.y.1).ne (congrArg siteK e)).elim
    · exact ((a.x.2.trans (b.y.1.trans (b.y.2.trans b.z.1))).ne (congrArg siteK e)).elim
  · rcases inc g.b (by simp [Triad.support]) with e | e | e
    · exact ((b.x.2.trans a.y.1).ne (congrArg siteK e.symm)).elim
    · exact e
    · exact ((a.y.2.trans b.z.1).ne (congrArg siteK e)).elim

theorem Good.bounds {L C : ℝ} (hL : 0 < L) (hC : C ≤ 1) {g : Triad} (a : Good L g) :
    L ≤ (frequencies g).sum ∧ (frequencies g).sum ≤ 100*L ∧
    C*L ≤ (frequencies g).x ∧ C*L ≤ (frequencies g).y ∧ C*L ≤ (frequencies g).z ∧
    C*L^2 ≤ |V g| := by
  have h := mul_le_of_le_one_left hL.le hC
  have hx := a.x
  have hy := a.y
  have hz := a.z
  refine ⟨?_,?_,?_,?_,?_,(mul_le_of_le_one_left (sq_nonneg L) hC).trans a.bound⟩ <;>
    simp only [Triple.sum,frequencies] <;> linarith [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2]

#print axioms select
#print axioms Good.recover

end ADM.Quantum.HJ.TensorCubic.Shell
