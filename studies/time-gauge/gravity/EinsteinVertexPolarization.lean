import EinsteinVertexTriad
import LatticeTTBasis

/-! A uniform lower bound in the chosen orthogonal polarization basis.
No alignment assumption between the test tensors and the basis is used. -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

open LatticeTT

theorem vertex_cycle (A B C : Tensor R) : vertex A B C = vertex B C A := by
  unfold vertex
  ring

theorem vertex_add (A D B C : Tensor R) :
    vertex (A+D) B C = vertex A B C + vertex D B C := by
  simp only [vertex,ordered_add₁,ordered_add₂,ordered_add₃]
  ring

theorem vertex_linear (a : ℝ) (A B C : Tensor R) :
    vertex (a • A) B C = a * vertex A B C := by
  simpa only [one_smul,mul_one] using vertex_smul a 1 1 A B C

theorem wave_expand {p : Lattice} {A : Tensor ℝ} (hp : p ≠ 0) (hA : TT p A) (a : ℝ) :
    tensor p A a = (pair (pol p 0) A / 2) • tensor p (pol p 0) a +
      (pair (pol p 1) A / 2) • tensor p (pol p 1) a := by
  have h := mode_expand hp hA a
  rw [Fin.sum_univ_two] at h
  exact funext fun i => funext fun j => congrFun h (some (i,j))

/-- Cauchy–Schwarz with Parseval in the two-dimensional TT fiber.
The nonnegative error is the square of the perpendicular component. -/
theorem projection_sq {p : Lattice} {A : Tensor ℝ} (hp : p ≠ 0)
    (hA : TT p A) (hu : pair A A = 2) (a : ℝ) (B C : Tensor R) :
    vertex (tensor p A a) B C ^ 2 ≤
      ∑ i : Fin 2, vertex (tensor p (pol p i) a) B C ^ 2 := by
  let x := pair (pol p 0) A / 2
  let y := pair (pol p 1) A / 2
  have unit : x^2 + y^2 = 1 := by
    have e := pol_parseval hp hA A
    rw [hu,Fin.sum_univ_two] at e
    unfold x y
    linarith
  let u := vertex (tensor p (pol p 0) a) B C
  let v := vertex (tensor p (pol p 1) a) B C
  rw [wave_expand hp hA a,vertex_add,vertex_linear,vertex_linear,Fin.sum_univ_two]
  change (x * u + y * v)^2 ≤ u^2 + v^2
  calc
    _ ≤ (x * u + y * v)^2 + (x * v - y * u)^2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = (x^2 + y^2) * (u^2 + v^2) := by ring
    _ = _ := by rw [unit,one_mul]

theorem projection_one {p : Lattice} {A : Tensor ℝ} (hp : p ≠ 0)
    (hA : TT p A) (hu : pair A A = 2) (a : ℝ) (B C : Tensor R) :
    ∃ i : Fin 2, vertex (tensor p A a) B C ^ 2 ≤
      2 * vertex (tensor p (pol p i) a) B C ^ 2 := by
  have e := projection_sq hp hA hu a B C
  rw [Fin.sum_univ_two] at e
  by_contra! hn
  linarith [hn 0,hn 1]

/-- At least one of the eight basis channels carries at least one eighth
of the squared vertex of any normalized test triangle. -/
theorem projection_three {p q r : Lattice} {A B C : Tensor ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (ha : TT p A) (hb : TT q B) (hc : TT r C)
    (ua : pair A A = 2) (ub : pair B B = 2) (uc : pair C C = 2)
    (a b c : ℝ) :
    ∃ i j l : Fin 2, vertex (tensor p A a) (tensor q B b) (tensor r C c) ^ 2 ≤
      8 * vertex (tensor p (pol p i) a) (tensor q (pol q j) b) (tensor r (pol r l) c) ^ 2 := by
  obtain ⟨i,hi⟩ := projection_one hp ha ua a (tensor q B b) (tensor r C c)
  obtain ⟨j,hj⟩ := projection_one hq hb ub b (tensor r C c) (tensor p (pol p i) a)
  obtain ⟨l,hl⟩ := projection_one hr hc uc c (tensor p (pol p i) a) (tensor q (pol q j) b)
  rw [vertex_cycle (tensor p (pol p i) a)] at hi
  rw [vertex_cycle (tensor q (pol q j) b)] at hj
  rw [vertex_cycle (tensor r (pol r l) c)] at hl
  exact ⟨i,j,l,by linarith⟩

theorem exists_pol_sq {n : ℕ} (hn : 0 < n) :
    ∃ i j l : Fin 2, (697/100 * (n:ℝ)^2)^2 ≤
      8 * vertex (tensor (k₁ n) (pol (k₁ n) i) (Real.pi/2))
        (tensor (k₂ n) (pol (k₂ n) j) (Real.pi/2))
        (tensor (k₃ n) (pol (k₃ n) l) (Real.pi/2)) ^ 2 := by
  rw [← vertex_triangle hn]
  exact projection_three (ne₁ hn) (ne₂ hn) (ne₃ hn) (tt₁ n) (tt₂ n) (tt₃ n)
    norm₁ norm₂ norm₃ _ _ _

theorem exists_pol {n : ℕ} (hn : 0 < n) :
    ∃ i j l : Fin 2, 697/800 * (n:ℝ)^2 ≤
      |vertex (tensor (k₁ n) (pol (k₁ n) i) (Real.pi/2))
        (tensor (k₂ n) (pol (k₂ n) j) (Real.pi/2))
        (tensor (k₃ n) (pol (k₃ n) l) (Real.pi/2))| := by
  obtain ⟨i,j,l,h⟩ := exists_pol_sq hn
  refine ⟨i,j,l,?_⟩
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs]
  nlinarith [sq_nonneg ((n:ℝ)^2)]

theorem vertex_phase_rule {p q r : Lattice} (h : p+q+r = 0)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (A B C : Tensor ℝ) (a b c : ℝ) :
    vertex (tensor p A a) (tensor q B b) (tensor r C c) =
      -vertex (tensor p A (Real.pi/2)) (tensor q B (Real.pi/2))
        (tensor r C (Real.pi/2)) * Real.sin (a+b+c) := by
  rw [vertex_closed h hp hq hr,vertex_closed h hp hq hr,Real.sin_add_pi_div_two,
    add_halves,Real.cos_pi]
  ring

theorem pol_phase {n : ℕ} (hn : 0 < n) (i j l : Fin 2) (a b c : ℝ) :
    vertex (tensor (k₁ n) (pol (k₁ n) i) a)
      (tensor (k₂ n) (pol (k₂ n) j) b) (tensor (k₃ n) (pol (k₃ n) l) c) =
      -vertex (tensor (k₁ n) (pol (k₁ n) i) (Real.pi/2))
        (tensor (k₂ n) (pol (k₂ n) j) (Real.pi/2))
        (tensor (k₃ n) (pol (k₃ n) l) (Real.pi/2)) * Real.sin (a+b+c) :=
  vertex_phase_rule (triangle n) (ne₁ hn) (ne₂ hn) (ne₃ hn) _ _ _ a b c

#print axioms projection_sq
#print axioms projection_three
#print axioms exists_pol_sq
#print axioms exists_pol
#print axioms vertex_phase_rule
#print axioms pol_phase
end ADM.Quantum.EinsteinVertex
