import ClockFlow.BoostCone

/-! Two commuting half-line actions on the same ordered family of
algebras. Apply this after the one-square test. -/
noncomputable section
namespace ClockFlow.Wedge
variable {u v x y r : ℝ}
variable {G L : Type*} [Group G] [PartialOrder L] [MulAction G L] {M : L} {U V : ℝ → G}

def moves (U V : ℝ → G) (x y : ℝ) := U x*V y
def atPoint (M : L) (U V : ℝ → G) (x y : ℝ) := moves U V x y • M
def inside (M : L) (U V : ℝ → G) (x y : ℝ) := atPoint M U V x y ≤ M

structure Axes (M : L) (U V : ℝ → G) : Prop where
  iso : ∀ (g : G) (X Y : L), g • X ≤ g • Y ↔ X ≤ Y
  u0 : U 0 = 1
  v0 : V 0 = 1
  ua : ∀ a b, U (a+b)=U a*U b
  va : ∀ a b, V (a+b)=V a*V b
  un : U 1 • M < M
  vn : V 1 • M < M
  up : ∀ t, 0 ≤ t → U t • M ≤ M
  vp : ∀ t, 0 ≤ t → V t • M ≤ M
  boost : ∀ r, 0 < r → ∃ g : G, g • M = M ∧
    (∀ u, g*U u=U (r*u)*g) ∧ (∀ v, g*V v=V (v/r)*g)
  closedU : IsClosed {v | inside M U V (-1) v}
  closedV : IsClosed {u | inside M U V u (-1)}

def Flat (U V : ℝ → G) := ∀ u v, Commute (U u) (V v)

namespace Axes
variable (a : Axes M U V) (p : Flat U V)
include a

theorem origin : atPoint M U V 0 0 = M := by simp [atPoint,moves,a.u0,a.v0]

theorem scale (hr : 0 < r) (k : inside M U V x y) : inside M U V (r*x) (y/r) := by
  obtain ⟨g,e,f,h⟩ := a.boost r hr
  have m := (a.iso g _ _).mpr k
  rwa [atPoint,moves,← mul_smul,← mul_assoc,f,mul_assoc,h,← mul_assoc,mul_smul,e] at m

theorem proper₁ : ¬ inside M U V (-1) 0 := by
  intro h
  have k := (a.iso (U 1) _ _).mpr h
  rw [atPoint,moves,a.v0,mul_one,← mul_smul,← a.ua,add_neg_cancel,a.u0,one_smul] at k
  exact a.un.not_ge k

theorem proper₂ : ¬ inside M U V 0 (-1) := by
  intro h
  have k := (a.iso (V 1) _ _).mpr h
  rw [atPoint,moves,a.u0,one_mul,← mul_smul,← a.va,add_neg_cancel,a.v0,one_smul] at k
  exact a.vn.not_ge k

include p

theorem translate (x y u v : ℝ) :
    moves U V x y • atPoint M U V u v = atPoint M U V (x+u) (y+v) := by
  unfold atPoint moves
  rw [← mul_smul,a.ua,a.va,← mul_assoc, mul_assoc (U x) (V y),(p _ _).symm.eq]
  simp only [mul_assoc]

theorem cone : Cone (inside M U V) := by
  refine ⟨?_,?_,fun _ _ _ => a.scale,a.closedU,a.closedV,a.proper₁,a.proper₂⟩
  · intro x y hx hy
    unfold inside atPoint moves
    rw [mul_smul]
    exact ((a.iso (U x) _ _).mpr (a.vp y hy)).trans (a.up x hx)
  · intro x y u v h g
    unfold inside
    rw [← a.translate p]
    exact ((a.iso (moves U V x y) _ _).mpr g).trans h

theorem order : atPoint M U V x y ≤ atPoint M U V u v ↔ u ≤ x ∧ v ≤ y := by
  have t := a.iso (moves U V u v) (atPoint M U V (x-u) (y-v)) M
  rw [a.translate p,add_sub_cancel,add_sub_cancel] at t
  have r := (a.cone p).exact (x := x-u) (y := y-v)
  rw [sub_nonneg,sub_nonneg] at r
  exact t.trans r

theorem injective : atPoint M U V x y = atPoint M U V u v ↔ x=u ∧ y=v := by
  rw [le_antisymm_iff,a.order p,a.order p]
  exact ⟨fun h => ⟨le_antisymm h.2.1 h.1.1,le_antisymm h.2.2 h.1.2⟩,
    fun h => by rw [h.1,h.2]; simp⟩

end Axes
end ClockFlow.Wedge
