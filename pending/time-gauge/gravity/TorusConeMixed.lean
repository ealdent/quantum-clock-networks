import ScaleTTUV

/-! # Polarizing the affine metric cubic at arbitrary matched eigenmodes -/
noncomputable section
namespace ADM.Quantum.TorusCone
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open LatticeTT (freq TT tensor pol projectTT)
open TensorForm (Ray Forward forward_ne)
open ScaleTT (waveTrace waveMomentum)
open LatticeReduced (kineticCubic curvatureCubic dual stiffness)
open EinsteinVertex (vertex angular k₁ k₂ k₃ A₁ A₂ A₃ tt₁ tt₂ tt₃)
open scoped Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000

open LatticeLift (rate_pair pair_rate)

def mix {α β : Type} [Add α] [AddCommGroup β] (f : α → β) (a b c : α) : β :=
  f (a+b+c) - f (a+b) - f (a+c) - f (b+c) + f a + f b + f c

def six {α β : Type} [Add β] (f : α → α → α → β) (a b c : α) : β :=
  f a b c + f a c b + f b a c + f b c a + f c a b + f c b a

theorem mix_tri {α β : Type} [Add α] [AddCommGroup β] (f : α → α → α → β)
    (h₁ : ∀ a b c d, f (a+d) b c = f a b c + f d b c)
    (h₂ : ∀ a b c d, f a (b+d) c = f a b c + f a d c)
    (h₃ : ∀ a b c d, f a b (c+d) = f a b c + f a b d) (a b c : α) :
    mix (fun x => f x x x) a b c = six f a b c := by
  simp only [mix,h₁,h₂,h₃,six]
  abel

/-- Metric direction, matched dual momentum, metric stiffness. -/
abbrev Packet := Tensor R × Tensor R × Tensor R

def packet (A : Tensor R) (m : ℝ) : Packet := (A,(m/2) • A,(m^2/2) • A)

def tri (u v w : Packet) : ℝ :=
  EinsteinVertex.ordered u.1 v.1 w.1 +
  waveTrace u.2.1 v.1 w.2.1 + waveTrace u.2.1 v.2.1 w.1 +
  (1/2) * waveTrace u.2.2 v.1 w.1

theorem tri₁ (a b c d : Packet) : tri (a+d) b c = tri a b c + tri d b c := by
  simp only [tri,Prod.fst_add,Prod.snd_add,EinsteinVertex.ordered_add₁,waveTrace,add_pair,map_add]
  ring

theorem tri₂ (a b c d : Packet) : tri a (b+d) c = tri a b c + tri a d c := by
  simp only [tri,Prod.fst_add,Prod.snd_add,EinsteinVertex.ordered_add₂,waveTrace,add_act,pair_add,map_add]
  ring

theorem tri₃ (a b c d : Packet) : tri a b (c+d) = tri a b c + tri a b d := by
  simp only [tri,Prod.fst_add,Prod.snd_add,EinsteinVertex.ordered_add₃,waveTrace,act_add,pair_add,map_add]
  ring

theorem trace_scale (a b c : ℝ) (A B C : Tensor R) :
    waveTrace (a • A) (b • B) (c • C) = (a*b*c) * waveTrace A B C := by
  rw [waveTrace,rate_pair,EinsteinVertex.tensor_cast b,EinsteinVertex.tensor_cast c,
    scale_act,act_scale,← EinsteinVertex.tensor_cast c,← EinsteinVertex.tensor_cast b,
    pair_rate,pair_rate,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,waveTrace]
  ring

theorem tri_packet (A B C : Tensor R) (a b c : ℝ) :
    tri (packet A a) (packet B b) (packet C c) =
      EinsteinVertex.ordered A B C + (a*c + a*b + a^2)/4 * waveTrace A B C := by
  have h₁ := trace_scale (a/2) 1 (c/2) A B C
  have h₂ := trace_scale (a/2) (b/2) 1 A B C
  have h₃ := trace_scale (a^2/2) 1 1 A B C
  simp only [one_smul] at h₁ h₂ h₃
  simp only [tri,packet,h₁,h₂,h₃]
  ring

private theorem swap₁ (A B : Tensor R) {C : Tensor R} (hc : Sym C) :
    waveTrace A B C = waveTrace B A C := by
  rw [waveTrace,pair_act_right,sym_transpose hc,pair_comm,waveTrace]

private theorem swap₂ (A : Tensor R) {B : Tensor R} (hb : Sym B) (C : Tensor R) :
    waveTrace A B C = waveTrace C B A := by
  rw [waveTrace,pair_act,sym_transpose hb,pair_comm,waveTrace]

theorem six_packet {A B C : Tensor R} (ha : Sym A) (hb : Sym B) (hc : Sym C) (a b c : ℝ) :
    six tri (packet A a) (packet B b) (packet C c) =
      vertex A B C + (a+b+c)^2/2 * waveTrace A B C := by
  have h₁ := swap₁ B A hc
  have h₂ := swap₂ C hb A
  have h₃ := (swap₁ B C ha).trans h₂
  have h₄ := (swap₂ C ha B).trans h₁
  have h₅ := (swap₂ A hc B).trans h₃
  simp only [six,tri_packet,h₁,h₂,h₃,h₄,h₅,vertex]
  ring

#print axioms mix_tri
#print axioms six_packet

end ADM.Quantum.TorusCone
