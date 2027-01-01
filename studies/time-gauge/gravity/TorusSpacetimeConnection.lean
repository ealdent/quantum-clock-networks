import TorusSpacetimeKoszul

/-! # The connection and curvature as functions only of the spacetime metric

The connection in this module is computed from the frame metric, the frame
and their derivatives. It does not use canonical momentum. -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Spacetime
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000


namespace Leaf
variable (f : Leaf)

def inverse : Form
  | none,none => -1
  | some i,some j => f.m.b i j
  | _,_ => 0

theorem raise_lower (Y : Symbols) (k i j : Axis) :
    (∑ l, f.inverse k l * f.lower Y i j l) = Y k i j := by
  cases k with
  | none =>
    simp only [Fintype.sum_option,inverse,f.lower_time,zero_mul,sum_const_zero]
    ring
  | some k =>
    simp only [Fintype.sum_option,inverse,f.lower_space,zero_mul,zero_add]
    rw [← sum_hit f.m.b f.m.q f.m.inverse (fun s => Y (some s) i j) k]
    exact sum_congr rfl fun l _ => congrArg (_ * ·)
      (sum_congr rfl fun s _ => by rw [f.m.sq l s,mul_comm])

end Leaf

/-- Twice the lowered Levi-Civita coefficients via Koszul. -/
def twice (F : ℝ → Leaf) (i j k : Axis) :=
  let f := F 0
  eD f i (fun t => (F t).metric j k) + eD f j (fun t => (F t).metric k i) -
  eD f k (fun t => (F t).metric i j) +
  f.lower f.bracket i j k - f.lower f.bracket j k i + f.lower f.bracket k i j

/-- Levi-Civita coefficients at the centre of the time path. -/
def lc (F : ℝ → Leaf) : Symbols := fun k i j =>
  ∑ l, (F 0).inverse k l * (half R * twice F i j l)

theorem lc_eq {F : ℝ → Leaf} {Λ : R} (h : Evolution F Λ) : lc F = (F 0).gamma := by
  have he (i j l : Axis) : half R * twice F i j l = (F 0).lower (F 0).gamma i j l := by
    rw [twice,← koszul h,← mul_assoc,mul_comm (half R),two_half,one_mul]
  funext k i j
  simp only [lc,he,Leaf.raise_lower]

/-- Riemann tensor from an actual curve of connection coefficients in the
moving frame. No use of the equations of motion or canonical momentum. -/
def curvature (f : Leaf) (Y : ℝ → Symbols) (i j k l : Axis) :=
  eD f k (fun t => Y t i l j) - eD f l (fun t => Y t i k j) +
  ∑ a, (Y 0 a l j * Y 0 i k a - Y 0 a k j * Y 0 i l a -
    f.bracket a k l * Y 0 i a j)

theorem Normal.congr {f : Leaf} {x y : Field} {v : R} (h : Normal f x v)
    (he : x =ᶠ[𝓝 0] y) : Normal f y v := by
  unfold Normal
  rw [← he.self_of_nhds]
  exact JetVariation.congr h he

theorem nD_congr {f : Leaf} {x y : Field} (he : x =ᶠ[𝓝 0] y) :
    nD f x = nD f y := by
  by_cases h : ∃ v, Normal f x v
  · obtain ⟨v,hv⟩ := h
    rw [hv.read,(hv.congr he).read]
  · have h' : ¬∃ v, Normal f y v := fun ⟨v,hv⟩ => h ⟨v,hv.congr he.symm⟩
    simp only [nD,dif_neg h,dif_neg h']

theorem curvature_eq {F : ℝ → Leaf} {Y : ℝ → Symbols}
    (h : ∀ᶠ t in 𝓝 0, Y t = (F t).gamma) (i j k l : Axis) :
    curvature (F 0) Y i j k l = riemann F i j k l := by
  have h0 := h.self_of_nhds
  have e (s r : Axis) :
      eD (F 0) s (fun t => Y t i r j) = eD (F 0) s (fun t => (F t).gamma i r j) := by
    cases s
    · exact nD_congr (h.mono fun t ht => by dsimp only; rw [ht])
    · simp only [eD,h0]
  rw [curvature,riemann,e,e,h0]

#print axioms lc_eq
#print axioms curvature_eq

end ADM.Quantum.TorusAtlas.Spacetime
