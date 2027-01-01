import SliceSymbolSections
import SliceSymbolLapses

/-! # Point tests on a coordinate-stable space of sections -/
noncomputable section
namespace ADM.Slice.Symbol

open Module

variable {Ω E : Type*} [AddCommGroup E] [Module ℂ E]
variable {D : Submodule ℂ (Ω → E)} {p q : Ω → ℂ}
variable {H K P Q : End ℂ D} {A B : Ω → End ℂ E}
variable {h : ℝ} {N M : X → ℝ} {x y : X}

variable {hp : Stable D p} {hq : Stable D q}

/-- A common test domain, two scalar multiplication rules, and the same
normal coefficients for each lapse. Each coefficient may vary with the surface. -/
structure Rule (H : End ℂ D) (hp : Stable D p) (hq : Stable D q)
    (h : ℝ) (N : X → ℝ) (x y : X) (A B : Ω → End ℂ E) : Prop where
  left : Leibniz H hp (fun o => coefficient h N x (A o))
  right : Leibniz H hq (fun o => coefficient h N y (B o))

theorem Rule.normal (hH : Rule H hp hq h N x y A B) (o : Ω) :
    Normal (evaluation D o) H (mult hp) (mult hq) h N x y (A o) (B o) :=
  hH.left.principal hH.right o

theorem Rule.add_fiber {U : End ℂ D} {R : Ω → End ℂ E}
    (hH : Rule H hp hq h N x y A B) (hu : Acts U R) :
    Rule (H+U) hp hq h N x y A B :=
  ⟨hH.left.add_fiber hu, hH.right.add_fiber hu⟩

/-- Exact equivalence for this mixed second-order test alone. It does not
impose the required values of lower-order terms in the deformation algebra. -/
theorem first_iff (hh : h ≠ 0) (hd : det N M x y ≠ 0)
    (hH : Rule H hp hq h N x y A B) (hK : Rule K hp hq h M x y A B)
    (hc : ∀ v : E, (fun _ : Ω => v) ∈ D) :
    FirstOrder (br H K) (mult hp) (mult hq) ↔ ∀ o, A o * B o = B o * A o := by
  constructor
  · exact fun hHK o => forces hh hd (hH.normal o) (hK.normal o) hHK (eval_surjective o hc)
  intro hc'
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  funext o
  change evaluation D o (br (br (br H K) (mult hp)) (mult hq) w) = 0
  have hbr : br (A o) (B o) = 0 := sub_eq_zero.mpr (hc' o)
  rw [two_point_bracket (hH.normal o) (hK.normal o), hbr, LinearMap.zero_apply, smul_zero]

/-- This remains exact for independent arbitrary order-zero additions,
including coefficients depending nonlocally on the embedding. -/
theorem first_iff_perturb {U V : End ℂ D} {R T : Ω → End ℂ E}
    (hh : h ≠ 0) (hd : det N M x y ≠ 0)
    (hH : Rule H hp hq h N x y A B) (hK : Rule K hp hq h M x y A B)
    (hc : ∀ v : E, (fun _ : Ω => v) ∈ D) (hu : Acts U R) (hv : Acts V T) :
    FirstOrder (br (H + U) (K + V)) (mult hp) (mult hq) ↔
    FirstOrder (br H K) (mult hp) (mult hq) := by
  exact (first_iff hh hd (hH.add_fiber hu) (hK.add_fiber hv) hc).trans
    (first_iff hh hd hH hK hc).symm

variable {χ : Ω → Surface} {o : Ω} {μ ν : V →L[ℝ] ℝ}

/-- The literal mixed test. Its value at surface u is
`(μ (χ u x) - μ (χ o x)) (ν (χ u y) - ν (χ o y)) v`. -/
def testSection (hp : Stable D (coord χ o x μ)) (hq : Stable D (coord χ o y ν))
    (v : E) (hv : (fun _ : Ω => v) ∈ D) : D :=
  mult hp (mult hq ⟨_, hv⟩)

theorem section_apply (hp : Stable D (coord χ o x μ)) (hq : Stable D (coord χ o y ν))
    (v : E) (hv : (fun _ : Ω => v) ∈ D) (u : Ω) :
    (testSection hp hq v hv).val u =
      (coord χ o x μ u * coord χ o y ν u) • v :=
  product_apply hp hq ⟨_, hv⟩ u

variable {hx : Stable D (coord χ o x μ)} {hy : Stable D (coord χ o y ν)}

theorem section_test (hH : Rule H hx hy h N x y A B) (hK : Rule K hx hy h M x y A B)
    (v : E) (hv : (fun _ : Ω => v) ∈ D) :
    (br H K (testSection hx hy v hv)).val o =
      (-((h : ℂ)^2) * (det N M x y : ℂ)) • (A o (B o v) - B o (A o v)) :=
  two_point (centered_coord hx) (centered_coord hy) (hH.normal o) (hK.normal o) ⟨_, hv⟩

/-- Testing the bracket at one surface only, on centered products times
constants only, already forces commutation there. -/
theorem section_forces (hh : h ≠ 0) (hd : det N M x y ≠ 0)
    (hH : Rule H hx hy h N x y A B) (hK : Rule K hx hy h M x y A B)
    (hc : ∀ v : E, (fun _ : Ω => v) ∈ D)
    (hclose : ∀ v, (br H K (testSection hx hy v (hc v))).val o = 0) :
    A o * B o = B o * A o := by
  ext v
  exact forces_test hh hd (centered_coord hx) (centered_coord hy)
    (hH.normal o) (hK.normal o) ⟨_, hc v⟩ (hclose v)

/-- Six brackets with the unit lapse. The right side can be any first-order
operator for each pair. Only equality on the displayed tests at o is used. -/
theorem section_seven {K R : Channel → End ℂ D} (hh : h ≠ 0) (hxy : Separated x y)
    (hH : Rule H hx hy h 1 x y A B) (hK : ∀ i, Rule (K i) hx hy h (pulse i) x y A B)
    (hc : ∀ v : E, (fun _ : Ω => v) ∈ D)
    (hr : ∀ i, FirstOrder (R i) (mult hx) (mult hy))
    (hclose : ∀ i v, (br H (K i) (testSection hx hy v (hc v))).val o =
                     (R i (testSection hx hy v (hc v))).val o) :
    A o * B o = B o * A o := by
  obtain ⟨i, hi⟩ := independent hxy
  apply section_forces hh hi hH (hK i) hc
  intro v
  rw [hclose]
  exact (hr i).vanish (centered_coord hx) (centered_coord hy) ⟨_, hc v⟩

#print axioms first_iff
#print axioms first_iff_perturb
#print axioms section_test
#print axioms section_seven
end ADM.Slice.Symbol
