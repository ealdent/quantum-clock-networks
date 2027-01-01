import ScalarWardSpatial

/-! # Filtration by the length of the exterior product -/
noncomputable section
namespace ADM.Quantum.ScalarWard.Four
open JetWard JetWard.Regulated TorusSpace Filter Electric
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 2200000

structure Low (j : ℕ) (x : V) : Prop where
  one : j < 1 → (upper x).1=0 ∧ (lower x).1=0
  two : j < 2 → (upper x).2.1=0 ∧ (lower x).2.1=0
  three : j < 3 → (upper x).2.2=0 ∧ (lower x).2.2=0
  four : j < 4 → roof x=0

variable {j : ℕ} {x y : V}

theorem Low.add (hx : Low j x) (hy : Low j y) : Low j (x+y) := by
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := hx.one h
    obtain ⟨hc,hd⟩ := hy.one h
    simp [upper,lower] at ha hb hc hd ⊢
    simp [ha,hb,hc,hd]
  · intro h
    obtain ⟨ha,hb⟩ := hx.two h
    obtain ⟨hc,hd⟩ := hy.two h
    simp [upper,lower] at ha hb hc hd ⊢
    simp [ha,hb,hc,hd]
  · intro h
    obtain ⟨ha,hb⟩ := hx.three h
    obtain ⟨hc,hd⟩ := hy.three h
    simp [upper,lower] at ha hb hc hd ⊢
    simp [ha,hb,hc,hd]
  · intro h
    change roof x + roof y = 0
    rw [hx.four h,hy.four h,add_zero]

theorem Low.scale (hx : Low j x) (a : ℝ) : Low j (a • x) := by
  constructor
  · intro h
    change a • (upper x).1 = 0 ∧ a • (lower x).1 = 0
    rw [(hx.one h).1,(hx.one h).2,smul_zero]
    exact ⟨rfl,rfl⟩
  · intro h
    change a • (upper x).2.1 = 0 ∧ a • (lower x).2.1 = 0
    rw [(hx.two h).1,(hx.two h).2,smul_zero]
    exact ⟨rfl,rfl⟩
  · intro h
    change a • (upper x).2.2 = 0 ∧ a • (lower x).2.2 = 0
    rw [(hx.three h).1,(hx.three h).2,smul_zero]
    exact ⟨rfl,rfl⟩
  · intro h
    change a * roof x = 0
    rw [hx.four h,mul_zero]

theorem Low.sub (hx : Low j x) (hy : Low j y) : Low j (x-y) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hx.add (hy.scale (-1))

theorem Low.action (hx : Low j x) (X : Drift) : Low j (D X x) := by
  constructor
  · intro h
    change topLie X (lower x).1=0 ∧ zeroLie X (upper x).1=0
    rw [(hx.one h).1,(hx.one h).2,map_zero,map_zero]
    exact ⟨rfl,rfl⟩
  · intro h
    change twoLie X (lower x).2.1=0 ∧ oneLie X (upper x).2.1=0
    rw [(hx.two h).1,(hx.two h).2,map_zero,map_zero]
    exact ⟨rfl,rfl⟩
  · intro h
    change oneLie X (lower x).2.2=0 ∧ twoLie X (upper x).2.2=0
    rw [(hx.three h).1,(hx.three h).2,map_zero,map_zero]
    exact ⟨rfl,rfl⟩
  · exact fun _ => rfl

theorem Low.mix1 (hx : Low j x) (h : j < 1) : (blend x).1 = 0 :=
  (congrArg₂ (· + ·) (hx.one h).1 (hx.one h).2).trans (zero_add _)
theorem Low.mix2 (hx : Low j x) (h : j < 2) : (blend x).2.1 = 0 :=
  (congrArg₂ (· + ·) (hx.two h).1 (hx.two h).2).trans (zero_add _)
theorem Low.mix3 (hx : Low j x) (h : j < 3) : (blend x).2.2 = 0 :=
  (congrArg₂ (· + ·) (hx.three h).1 (hx.three h).2).trans (zero_add _)

theorem Low.stop₁ (hx : Low j x) (h : j < 1) (f : R) : b₁ f x = 0 := by
  apply parts.injective
  simp [b₁_apply,first,hx.mix1 h,(hx.two (by omega)).1]

theorem Low.stop₂ (hx : Low j x) (h : j < 2) (f : R) : b₂ f x = 0 := by
  apply parts.injective
  simp [b₂_apply,second,hx.mix2 h,(hx.three (by omega)).1]

theorem Low.stop₃ (hx : Low j x) (h : j < 3) (f : R) : b₃ f x = 0 := by
  apply parts.injective
  simp [b₃_apply,finish,hx.mix3 h,hx.four (by omega)]

theorem low_zero (j : ℕ) : Low j 0 :=
  ⟨fun _ => ⟨rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩

theorem Low.first (hx : Low j x) (f : R) : Low (j+1) (b₁ f x) := by
  by_cases e : j < 1
  · rw [hx.stop₁ e]
    exact low_zero _
  exact ⟨by omega,by omega,fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩

theorem Low.second (hx : Low j x) (f : R) : Low (j+1) (b₂ f x) := by
  by_cases e : j < 2
  · rw [hx.stop₂ e]
    exact low_zero _
  exact ⟨by omega,by omega,by omega,fun _ => rfl⟩

theorem Low.finish (hx : Low j x) (f : R) : Low (j+1) (b₃ f x) := by
  by_cases e : j < 3
  · rw [hx.stop₃ e]
    exact low_zero _
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem Low.rise (hx : Low j x) (n : ℕ) (f : R) : Low (j+1) (H n f x) := by
  have h0 : Low (j+1) (b₀ f x) :=
    ⟨by omega,fun _ => ⟨rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩
  rw [H_apply]
  exact ((((h0.scale _).add ((hx.first f).scale _)).add ((hx.second f).scale _))).add
    ((hx.finish f).scale _)

theorem low_vac : Low 0 vac :=
  ⟨fun _ => ⟨rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩

#print axioms Low.action
#print axioms Low.rise
end ADM.Quantum.ScalarWard.Four
