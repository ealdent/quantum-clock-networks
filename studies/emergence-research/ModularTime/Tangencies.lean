import ModularTime.RealHull

/-! Nonzero signed lines have only the scalar phase tangent if the
central frequency is not an arithmetic midpoint of two others. -/
namespace ModularTime.Traces
open Real Finset Set MeasureTheory Returns Unwrap Comparison
open scoped ComplexConjugate
noncomputable section
variable {J : Type*} [Fintype J] {d : ℕ} {T S : J → ℝ} {o : J}
  {F : Dates.Sites d → ℝ} {B : Projection J} {i w : Dates.Sites d}

def extremal (F : Dates.Sites d → ℝ) :=
  ∀ k, F k ≠ 0 → ∀ i j, F i + F j = F k + F k → F i = F k

theorem generic_edges {n : ℕ} (simple : Function.Injective F)
    (no : extremal F) (many : 2*(d+1) ≤ n) :
    ∀ᵐ T : Fin n → ℝ, ∀ w, F w ≠ 0 → sharp F T w := by
  rw [ae_all_iff]
  intro w
  have h : Function.Injective (offsetList F w) := fun _ _ e => simple (sub_left_inj.mp e)
  by_cases nz : F w = 0
  · exact Filter.Eventually.of_forall fun _ n => (n nz).elim
  have s (i j) : -offsetList F w j = offsetList F w i → offsetList F w i = 0 := by
    intro e
    unfold offsetList at *
    exact sub_eq_zero.mpr (no w nz i j (by linarith))
  filter_upwards [reality _ h s (n := n) (by simpa [Dates.Sites] using many)] with T q
  intro _ v m j k
  obtain ⟨a,e⟩ := shifted m
  have u := q a (fun i => by rw [doubled,e];simp)
  have single (j : Fin n) : (v j:ℂ) = a w := by
    rw [← e,dot_apply,sum_eq_single w]
    · simp [character,offsetList,turn,phase]
    · intro l _ ne
      rw [u l (sub_ne_zero.mpr (simple.ne ne)),zero_mul]
    simp
  exact Complex.ofReal_injective ((single j).trans (single k).symm)

def torus (J : Type*) := {z : J → ℂ | ∀ j, ‖z j‖ = 1}
def normal (y v : J → ℂ) (j : J) := (v j * conj (y j)).re
def squares (v : J → ℂ) (j : J) : ℂ := ↑(‖v j‖^2)

theorem tangent_zero (c : cuts B F T) (e : sharp F T i)
    {v : J → ℂ} (m : B v = 0) (fix : v o = 0) (n : normal (line F T i) v = 0) :
    v = 0 := by
  let y := line F T i
  let a := fun j => (v j * conj (y j)).im
  have h (j) : v j = Complex.I*y j*(a j:ℂ) := by
    have z : v j * conj (y j) = (a j:ℂ)*Complex.I := by
      apply Complex.ext
      · simpa using (show (v j*conj (y j)).re = 0 from congrFun n j)
      simp [a]
    have b : conj (y j)*y j = 1 := neutral _
    calc
      v j = v j * (conj (y j)*y j) := by rw [b,mul_one]
      _ = _ := by rw [← mul_assoc,z];ring
  have f : tangent (T,F i) a = (2*(π:ℂ)) • v := by
    funext j
    rw [tangent_apply,Pi.smul_apply,smul_eq_mul,h j]
    change 2*↑π*Complex.I*y j*↑(a j) = _
    ring
  have p := e a (by rw [f];exact (hull F T).smul_mem _ ((c v).mp m))
  funext j
  have u : a o = 0 := by simp [a,fix]
  rw [h j,p j o,u]
  simp

end
end ModularTime.Traces
