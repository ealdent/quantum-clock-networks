import WhiteCubicTriad

/-! # Finite Fourier projections that see the cubic on all selected triples -/
noncomputable section
namespace ADM.Quantum.HalfFock.WhiteCubic
open TorusSpace Filter Axis
open Oscillator (Layer)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1100000

namespace Fourier
open DensityCov.Momentum (Label cosine sine)
open Oscillator.Approx
open Classical
variable {n : ℕ}


/-- The cutoff preserves all sine and cosine smears with components
between -6n and 6n. No condition is imposed outside the cube. -/
def Covers (A : Projection) (n : ℕ) : Prop := ∀ k : Label,
  (∀ i, |k i| ≤ 6*(n:ℤ)) → ∀ s : Bool, A.map (harmonic k s) = harmonic k s

def cube (n : ℕ) : Finset R :=
  let ks : Finset Label := Fintype.piFinset (fun _ => Finset.Icc (-(6*(n:ℤ))) (6*(n:ℤ)))
  (ks ×ˢ (Finset.univ : Finset Bool)).image fun p => harmonic p.1 p.2

theorem cube_covers (n : ℕ) : Covers (Projection.onto (cube n)) n := by
  intro k hk s
  apply Projection.fixes
  apply Finset.mem_image.mpr
  refine ⟨(k,s),Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_,Finset.mem_univ _⟩,rfl⟩
  exact fun i => Finset.mem_Icc.mpr (abs_le.mp (hk i))

private theorem local_triad (k l : Label) (a : R) (d : ℂ) :
    localForm a d (cosine k) (cosine l) (cosine (k+l)) -
    localForm a d (sine k) (sine l) (cosine (k+l)) +
    localForm a d (sine k) (cosine l) (sine (k+l)) +
    localForm a d (cosine k) (sine l) (sine (k+l)) = d * (avg a : ℂ) := by
  simp only [localForm,←mul_sub,←mul_add,←Complex.ofReal_sub,←Complex.ofReal_add,←map_sub,←map_add]
  congr 3
  calc
    _ = a * ((cosine k * cosine l - sine k * sine l) * cosine (k+l) +
         (sine k * cosine l + cosine k * sine l) * sine (k+l)) := by ring
    _ = a := by rw [←cos_add,←sin_add,circle,mul_one]

theorem test_project (a : R) (c : ℂ) {A : Projection} (hA : Covers A n)
    {u : Space} (hu : Invisible u) (x : Triad n) :
    ⟪test x,embed (projected A a c) - u⟫_ℂ = 6*c*(avg a:ℂ) := by
  have hl : ∀ i, |left x i| ≤ 6*(n:ℤ) := fun i => by
    obtain ⟨_,_,_,_,_,_⟩ := bounds x i
    rw [abs_le]; omega
  have hr : ∀ i, |right x i| ≤ 6*(n:ℤ) := fun i => by
    obtain ⟨_,_,_,_,_,_⟩ := bounds x i
    rw [abs_le]; omega
  have ht : ∀ i, |total x i| ≤ 6*(n:ℤ) := fun i => by
    obtain ⟨_,_,_,_,_,_⟩ := bounds x i
    rw [abs_le]; omega
  have e (s t r : Bool) : ⟪triple x s t r,embed (projected A a c) - u⟫_ℂ =
      localForm a (6*c) (harmonic (left x) s) (harmonic (right x) t)
        (harmonic (total x) r) := by
    rw [inner_sub_right]
    change coefficient (embed (projected A a c)) (harmonic (left x) s) (harmonic (right x) t)
      (harmonic (total x) r) - coefficient u _ _ _ = _
    rw [projected_coefficient,hu,sub_zero,hA _ hl,hA _ hr,hA _ ht]
  simp only [test,inner_add_left,inner_sub_left,e]
  exact local_triad _ _ _ _

#print axioms cube_covers
#print axioms test_project
end Fourier
end ADM.Quantum.HalfFock.WhiteCubic
