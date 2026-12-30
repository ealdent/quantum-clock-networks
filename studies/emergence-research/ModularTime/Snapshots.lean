import ModularTime.Competing
import ModularTime.TwoRates

/-! Recover an unknown Hamiltonian and the unknown date coordinates
simultaneously, up to an energy offset and affine time calibration. -/
namespace ModularTime.Dates
open Set Finset Real MeasureTheory Unwrap Returns
open scoped ComplexConjugate
noncomputable section
variable {d n : ℕ} {J : Type*}
variable {E H : Sites d → ℝ} {R S : Sites d → Sites d → ℂ}
variable {T V : J → ℝ} {U : Sites d → Sites d → ℂ}

def gap (E : Sites d → ℝ) (i j : Sites d) := (E i-E j)/(2*π)

theorem cell_turn (E : Sites d → ℝ) (R : Sites d → Sites d → ℂ)
    (t : ℝ) (i j : Sites d) :
    cell E R t (i,j) = R i j * turn (gap E i j*t) := by
  have q : 2*π*(gap E i j*t) = t*(E i-E j) := by
    unfold gap
    field_simp
  simp [cell,turn,phase,q,frequency,mul_assoc]

theorem advance (u v : ℝ) :
    turn u * turn (v-u) = turn v := by
  rw [turn,turn,turn,← phase_add]
  congr 1
  ring

theorem shifts (v : visible R) (A : Alternative E R T H S V U)
    {e : Equiv.Perm (Sites d)} (h : aligned U e) (i j : Sites d) (l o : J) :
    turn (gap H (e i) (e j)*(V l-V o)) = turn (gap E i j*(T l-T o)) := by
  by_cases q : i = j
  · simp [gap,q]
  let a := conj (U (e i) i) * R i j * U (e j) j
  have z : a ≠ 0 := mul_ne_zero (mul_ne_zero
    (by simpa using (h i).1 : conj (U (e i) i) ≠ 0) (v _ _ q)) (h j).1
  have expr (k : J) :
      a * turn (gap E i j*T k) = S (e i) (e j) * turn (gap H (e i) (e j)*V k) := by
    have g := A.matchCells (e i) (e j) k
    rw [h.read,cell_turn,cell_turn] at g
    rw [← g]
    unfold a
    ring
  apply mul_left_cancel₀ (show a * turn (gap E i j*T o) ≠ 0 from
    mul_ne_zero z (Complex.exp_ne_zero _))
  rw [mul_sub,mul_sub, mul_assoc a, mul_assoc a, advance, expr l,
    ← mul_assoc a,expr o,mul_assoc,advance]

def calibrated (E : Sites d → ℝ) (T : J → ℝ) (H : Sites d → ℝ)
    (V : J → ℝ) (U : Sites d → Sites d → ℂ) : Prop :=
  ∃ e c u v, aligned U e ∧ c ≠ (0:ℝ) ∧
    (∀ i, H (e i) = c*E i + u) ∧ (∀ t, V t = T t / c + v)

theorem certificate (v : visible R) (f : fixedLines E R T)
    (h i j : Sites d) (o p q : J)
    (phaseTest : free (gap E i h*(T p-T o)) (gap E i h*(T q-T o))
      (gap E j h*(T p-T o)) (gap E j h*(T q-T o)))
    (A : Alternative E R T H S V U) : calibrated E T H V U := by
  obtain ⟨e,lines⟩ := A.basis f
  obtain ⟨c,nz,eq,dur⟩ := identify (fun k => gap E k h) (fun k => gap H (e k) (e h))
    (fun t => T t-T o) (fun t => V t-V o) i j p q phaseTest
    (fun k t => shifts v A lines k h t o)
  refine ⟨e,c,H (e h)-c*E h,V o-T o/c,lines,nz,fun k => ?_,fun t => ?_⟩
  · have a := eq k
    unfold gap at a
    field_simp at a
    linarith
  have b := dur t
  rw [sub_div] at b
  linarith

/-- Full identification from at least 2D unlabelled matrices in
dimension D, except on a Lebesgue-null set of choices of times.
No genericity assumptions are imposed on the competing account. -/
theorem snapshots (simple : Function.Injective E) (v : visible R) (r : hermitian R)
    (h i j : Sites d) (irr : independent (gap E i h) (gap E j h))
    (o p q : Fin n) (op : o ≠ p) (oq : o ≠ q) (pq : p ≠ q) (enough : 2*(d+1) ≤ n) :
    ∀ᵐ T : Fin n → ℝ, ∀ H S V U, Alternative E R T H S V U → calibrated E T H V U := by
  filter_upwards [recover E R simple v r enough, generic irr o p q op oq pq]
    with T known phaseTest H S V U model
  exact certificate v known h i j o p q phaseTest model

end
end ModularTime.Dates
