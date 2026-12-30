import ModularTime.LineSigns

noncomputable section
namespace ModularTime.HiddenLine
open Set Real Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {K X S : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

variable {D : Table X K} {H' S' : Type*}
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
  {R : Realization D H} {R' : Realization D H'}

/-- Both amplitudes have the same real coordinates in the visible space
and along their respective distinguished unit vectors. -/
def Coupled (R : Realization D H) (R' : Realization D H') (i : X) (u : H) (w : H') :=
  ∃ v : K, ∃ a : ℝ, u = R.W v + a • R.h i ∧ w = R'.W v + a • R'.h i

namespace Coupled

variable {i : X} {u v : H} {w z : H'}

theorem visible (i : X) (x : K) : Coupled R R' i (R.W x) (R'.W x) :=
  ⟨x,0,by simp,by simp⟩

theorem add (a : Coupled R R' i u w) (b : Coupled R R' i v z) :
    Coupled R R' i (u+v) (w+z) := by
  obtain ⟨x,c,rfl,rfl⟩ := a
  obtain ⟨y,d,rfl,rfl⟩ := b
  exact ⟨x+y,c+d,by rw [map_add,add_smul]; abel,by rw [map_add,add_smul]; abel⟩

theorem sub (a : Coupled R R' i u w) (b : Coupled R R' i v z) :
    Coupled R R' i (u-v) (w-z) := by
  obtain ⟨x,c,rfl,rfl⟩ := a
  obtain ⟨y,d,rfl,rfl⟩ := b
  exact ⟨x-y,c-d,by rw [map_sub,sub_smul]; abel,by rw [map_sub,sub_smul]; abel⟩

theorem smul (a : Coupled R R' i u w) (c : ℝ) : Coupled R R' i (c • u) (c • w) := by
  obtain ⟨x,d,rfl,rfl⟩ := a
  exact ⟨c • x,c*d,by rw [map_smul,smul_add,smul_smul],by rw [map_smul,smul_add,smul_smul]⟩

theorem projected (i : X) (x : K) :
    Coupled R R' i (R.P i (R.W x)) (R'.P i (R'.W x)) :=
  ⟨D.A i x,⟪D.b i,x⟫_ℝ,R.project i x,R'.project i x⟩

theorem hidden (i : X) : Coupled R R' i (R.P i (R.h i)) (R'.P i (R'.h i)) := by
  simp only [Realization.h,Realization.leak,map_smul,map_sub,R.proj,R'.proj]
  exact ((projected _ _).sub (projected _ _)).smul _

theorem project (a : Coupled R R' i u w) :
    Coupled R R' i (R.P i u) (R'.P i w) := by
  obtain ⟨x,c,rfl,rfl⟩ := a
  rw [map_add,map_add,map_smul,map_smul]
  exact (projected i x).add ((hidden i).smul c)

theorem norm (a : Coupled R R' i u w) : ‖u‖^2 = ‖w‖^2 := by
  obtain ⟨x,c,rfl,rfl⟩ := a
  rw [norm_add_sq_real,norm_add_sq_real,R.W.norm_map,R'.W.norm_map,
    real_inner_smul_right,real_inner_smul_right,R.hidden,R'.hidden,
    norm_smul,norm_smul,R.normalized,R'.normalized]

theorem move (a : Coupled R R' i u w) {j : X} (f : R.h i = R.h j) (g : R'.h i = R'.h j) :
    Coupled R R' j u w := by
  obtain ⟨x,c,p,q⟩ := a
  exact ⟨x,c,by rw [p,f],by rw [q,g]⟩

end Coupled

end ModularTime.HiddenLine

