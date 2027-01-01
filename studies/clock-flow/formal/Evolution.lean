import ClockFlow.Schrodinger
import ClockFlow.Loop

/-! Compare the actual ordered gates with independent spectral exponentials.
The estimate holds on every prefix, for every input and for all dimensions. -/
noncomputable section
namespace ClockFlow.Fine
open Complex Finset
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {T : G →ₗ[ℂ] G} {h z : ℝ} {U : G ≃ₗᵢ[ℂ] G}

def Gate (T : G →ₗ[ℂ] G) (h z : ℝ) (U : G ≃ₗᵢ[ℂ] G) :=
  ∀ x, U (input T h z x) = output T h z x

theorem contact_data (p : 0 < z) (h : ℝ) :
    star (h : ℂ) = h ∧ star (I*z) = -(I*z) ∧ I*z ≠ 0 := by
  simp [p.ne']

theorem gate_realization [FiniteDimensional ℂ G] (t : T.IsSymmetric) (h : ℝ) (p : 0 < z) :
    (∃ U, Gate T h z U) ∧ ∀ u, ∃! x, input T h z x = u := by
  obtain ⟨a,b,c⟩ := contact_data p h
  obtain ⟨U,e⟩ := unitary_contact t a b c
  refine ⟨⟨U,fun x => ?_⟩,?_⟩
  · simpa [face,input,output,sub_eq_add_neg] using e x
  have v := face_bijective t a (show star (-(I*z)) = - -(I*z) by rw [star_neg,b])
    (neg_ne_zero.mpr c)
  have w : Function.Bijective (input T h z) := by
    simpa [face,input,sub_eq_add_neg,Function.Bijective,Function.Injective,Function.Surjective] using v
  intro u
  obtain ⟨x,hx⟩ := w.surjective u
  exact ⟨x,hx,fun _ y => w.injective (y.trans hx.symm)⟩

theorem gate_jump (g : Gate T h z U) {u x : G} (e : input T h z x = u) :
    U u = u + (2*I*z) • T x := by
  rw [← e,g,output,input]
  module

def charge (h z : ℝ) := 2*z*error h z + (2*z)^2

variable [FiniteDimensional ℂ G]

theorem step_error (t : T.IsSymmetric) (c : small T) (p : 0 < z)
    (g : load2 h z ≤ 1) (f : 2*z ≤ 1) (a : Gate T h z U) (u : G) :
    ‖U u - evolve t z u‖ ≤ charge h z * ‖u‖ := by
  obtain ⟨x,e⟩ := ((gate_realization t h p).2 u).exists
  have v : ‖(2*I*z) • T (x-u)‖ ≤ 2*z*error h z * ‖u‖ := by
    rw [norm_smul,norm_mul,norm_mul,Complex.norm_ofNat,norm_I,mul_one,norm_real,
      Real.norm_eq_abs,abs_of_pos p,mul_assoc (2*z)]
    exact mul_le_mul_of_nonneg_left ((c _).trans (display t c g p e)) (by positivity)
  rw [show U u - evolve t z u = (2*I*z) • T (x-u) -
        (evolve t z u - u - (2*I*z) • T u) by rw [gate_jump a e,map_sub,smul_sub]; abel,
    charge,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add v (tangent t c p.le f u))

variable {P : Type*} {H Z : P → ℝ} {F : P → G →ₗ[ℂ] G} {V : P → G ≃ₗᵢ[ℂ] G}

def ideal (t : ∀ i, (F i).IsSymmetric) (Z : P → ℝ) (i : P) := evolve (t i) (Z i)

theorem product_error (t : ∀ i, (F i).IsSymmetric) (c : ∀ i, small (F i))
    (p : ∀ i, 0 < Z i) (g : ∀ i, load2 (H i) (Z i) ≤ 1)
    (f : ∀ i, 2*Z i ≤ 1) (a : ∀ i, Gate (F i) (H i) (Z i) (V i))
    (l : List P) (u v : G) :
    ‖run (fun i => ⇑(V i)) l u - run (ideal t Z) l v‖ ≤
      ‖u-v‖ + (l.map (fun i => charge (H i) (Z i))).sum * ‖v‖ := by
  induction l generalizing u v with
  | nil => simp [run]
  | cons i l ih =>
    rw [run,run,List.map_cons,List.sum_cons]
    apply (ih _ _).trans
    have b := norm_sub_le (V i u - V i v) (ideal t Z i v - V i v)
    rw [sub_sub_sub_cancel_right,← map_sub,(V i).norm_map,norm_sub_rev (ideal t Z i v)] at b
    rw [ideal,conserve]
    unfold ideal at b
    linarith [step_error (t i) (c i) (p i) (g i) (f i) (a i) v]

end ClockFlow.Fine
