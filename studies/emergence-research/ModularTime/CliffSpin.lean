import ModularTime.CliffSign

noncomputable section
namespace ModularTime.Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open Set Submodule
variable {I V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {R : I → Op H} {f : I → V} {g : H} {n : ℕ} {x y : V} {A B : Op H}

variable {T : Type*} {L : T → V →ₗ[ℝ] V} {U : T → Op H}
variable {c s : T → ℝ}

theorem Lift.plus (p : Lift R f x A) (q : Lift R f x B) (a : ∀ i, Bit (R i))
    (h : GramOn R g f n) {v : H} (u : v ∈ sector R g (n+1)) : A v=B v := by
  apply sub_eq_zero.mp
  change (A-B) v=0
  apply vanish _ v u
  rintro (_|⟨i,l⟩) w
  · exact sub_eq_zero.mpr (p.eq q a h (root_mem R g n))
  have k : l.length ≤ n := by simpa using w
  have b := p.ac (.label i) h (branch_mem k)
  have d := q.ac (.label i) h (branch_mem k)
  have e := p.eq q a h (branch_mem k)
  rw [vector,sub_eq_zero,e] at b
  rw [vector,sub_eq_zero] at d
  have y := add_right_cancel (b.trans d.symm)
  rw [LinearMap.sub_apply,branch,yes_apply,map_smul,map_smul,map_add,map_add,e,y,sub_self]

theorem Stationary.second (D : Stationary R f g U L) (a : ∀ i, Bit (R i))
    (h : GramOn R g f n) (p : Lift R f x A) (t : T) (q : Lift R f (L t x) B)
    {v : H} (u : v ∈ sector R g (n+1)) : U t (A v)=B (U t v) := by
  obtain ⟨_,d,b⟩ := D.shift p t
  exact (b v).trans (d.plus q a h (D.push t u))

/-- With three questions, the product of the two real axis operators
already takes the prepared vector into its own energy sector. -/
theorem occupied (D : Stationary R f g U L) (a : ∀ i, Bit (R i)) (h : GramOn R g f 0)
    (w : Plane L x y c s) (p : Lift R f x A) (q : Lift R f y B) :
    ∃ z : ℂ, z • g=A (B g) := by
  apply D.simple
  intro t
  have r := root_mem R g 0
  rw [D.second a h p t (w.translated p q t) (q.moves r),
      D.action a h q t (w.translated' p q t) r,D.fixed]
  have k : (c t:ℂ)^2+(s t:ℂ)^2=1 := by exact_mod_cast w.circle t
  simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
    p.unit w.first h r,q.unit w.second h r,p.skew q w.cross h r]
  calc
    _ = ((c t:ℂ)^2+(s t:ℂ)^2) • A (B g) := by module
    _ = A (B g) := by rw [k,one_smul]

/-- Saturation of the volume coefficient suffices for a single
complex direction on this plane, even with just the state relation. -/
theorem dependent (a : ∀ i, Bit (R i)) (h : GramOn R g f 0)
    (w : Plane L x y c s) (p : Lift R f x A) (q : Lift R f y B)
    {z : ℂ} (b : z • g=A (B g)) (m : ‖z‖^2=1) : B g=z • A g := by
  have r := root_mem R g 0
  have j : A (B g-z • A g)=0 := by
    rw [map_sub,map_smul,p.unit w.first h r,b,sub_self]
  have k : ⟪B g-z • A g,B g-z • A g⟫_ℂ=0 := by
    rw [inner_sub_left,inner_smul_left,p.sym a,j,inner_zero_right,mul_zero,sub_zero,
      inner_sub_right,inner_smul_right,← p.sym a,← b,inner_smul_left,q.sym a,q.unit w.second h r]
    have t : z*conj z=1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,m,Complex.ofReal_one]
    rw [← mul_assoc,t,one_mul,sub_self]
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜:=ℂ)).mp k)

end ModularTime.Clifford

