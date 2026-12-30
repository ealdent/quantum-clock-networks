import ModularTime.CliffLift

noncomputable section
namespace ModularTime.Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open Set Submodule
variable {I V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {R : I → Op H} {f : I → V} {g : H} {n : ℕ} {x y : V} {A B : Op H}

variable {T : Type*} {L : T → V →ₗ[ℝ] V} {U : T → Op H}

/-- The orbit need not be a faithful group action. Only covariance and
a simple prepared line for the specified shifts enter here. -/
structure Stationary (R : I → Op H) (f : I → V) (g : H) (U : T → Op H)
    (L : T → V →ₗ[ℝ] V) : Prop where
  labels : ∀ t i, ∃ j, L t (f i)=f j ∧ ∀ v, U t (R i v)=R j (U t v)
  fixed : ∀ t, U t g=g
  simple : ∀ v, (∀ t, U t v=v) → ∃ z : ℂ, z • g=v

structure Plane (L : T → V →ₗ[ℝ] V) (x y : V) (c s : T → ℝ) : Prop where
  first : ‖x‖=1
  second : ‖y‖=1
  cross : ⟪x,y⟫_ℝ=0
  rotate : ∀ t, L t x=c t • x+s t • y
  turn : ∀ t, L t y=(-s t) • x+c t • y
  circle : ∀ t, c t^2+s t^2=1

theorem Stationary.push (s : Stationary R f g U L) (t : T) {v : H}
    (h : v ∈ sector R g n) : U t v ∈ sector R g n := by
  have b : sector R g n ≤ (sector R g n).comap (U t) := by
    apply span_le.mpr
    rintro _ ⟨l,d,rfl⟩
    apply Submodule.mem_comap.mpr
    have z : ∃ l' : List I, l'.length=l.length ∧ U t (branch R g l) = branch R g l' := by
      clear d
      induction l with
      | nil => exact ⟨[],rfl,s.fixed t⟩
      | cons i l ih =>
        obtain ⟨j,_,w⟩ := s.labels t i
        obtain ⟨l',q,u⟩ := ih
        exact ⟨j::l',by simp [q],by rw [branch,branch,yes_apply,yes_apply,map_smul,map_add,w,u]⟩
    obtain ⟨l',p,q⟩ := z
    rw [q]
    exact branch_mem (p.trans_le d)
  exact b h

theorem Stationary.shift (s : Stationary R f g U L) (p : Lift R f x A) (t : T) :
    ∃ B, Lift R f (L t x) B ∧ ∀ v, U t (A v)=B (U t v) := by
  induction p with
  | label i =>
    obtain ⟨j,u,w⟩ := s.labels t i
    rw [u]
    exact ⟨R j,.label j,w⟩
  | zero => rw [map_zero];exact ⟨0,.zero,by simp⟩
  | add _ _ u v =>
    obtain ⟨P,b,r⟩ := u
    obtain ⟨Q,d,w⟩ := v
    rw [map_add]
    exact ⟨P+Q,b.add d,by intro z;rw [LinearMap.add_apply,map_add,r,w,LinearMap.add_apply]⟩
  | scale c _ u =>
    obtain ⟨P,b,r⟩ := u
    rw [map_smul]
    exact ⟨_,b.scale c,by intro z;rw [LinearMap.smul_apply,map_smul,r,LinearMap.smul_apply]⟩

theorem Stationary.action (s : Stationary R f g U L)
    (a : ∀ i, Bit (R i)) (h : GramOn R g f n)
    (p : Lift R f x A) (t : T) (q : Lift R f (L t x) B)
    {v : H} (u : v ∈ sector R g n) : U t (A v)=B (U t v) := by
  obtain ⟨_,d,b⟩ := s.shift p t
  exact (b v).trans (d.eq q a h (s.push t u))

theorem Plane.translated {c s : T → ℝ} (w : Plane L x y c s)
    (p : Lift R f x A) (q : Lift R f y B) (t : T) :
    Lift R f (L t x) ((c t:ℂ) • A + (s t:ℂ) • B) := by
  rw [w.rotate];exact (p.scale _).add (q.scale _)

theorem Plane.translated' {c s : T → ℝ} (w : Plane L x y c s)
    (p : Lift R f x A) (q : Lift R f y B) (t : T) :
    Lift R f (L t y) ((-s t:ℂ) • A + (c t:ℂ) • B) := by
  rw [w.turn,← Complex.ofReal_neg]
  exact (p.scale _).add (q.scale _)

end ModularTime.Clifford

