import SkewFull
noncomputable section
namespace SkewPair
open PowerSeries Matrix
variable {K : Type} [Field K] (t : Twist K)

def degree (x : B t) := x.val.det.order.toNat

theorem degMul {x y : B t} (h : x*y ≠ 0) : degree t (x*y) = degree t x + degree t y := by
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp h
  unfold degree
  change (x.val * y.val).det.order.toNat = _
  rw [Matrix.det_mul,order_mul]
  exact ENat.toNat_add (order_eq_top.not.mpr (mt (zeroOfDet t ⊤ x) hx))
    (order_eq_top.not.mpr (mt (zeroOfDet t ⊤ y) hy))

theorem degZ : degree t (z t) = 1 := by
  unfold degree
  simp [z,pk,pair,Matrix.det_fin_two]

theorem comparable (n : ℕ) (x y : B t) (h : degree t x ≤ n) :
    ((∃ u, y = x*u) ∨ ∃ u, x = y*u) ∧ ((∃ u, y = u*x) ∨ ∃ u, x = u*y) := by
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    by_cases hx : x = 0
    · exact ⟨Or.inr ⟨0,by simp [hx]⟩,Or.inr ⟨0,by simp [hx]⟩⟩
    by_cases a : res t x ≠ 0
    · obtain ⟨u,rfl⟩ := unit t a
      exact ⟨Or.inl ⟨↑u⁻¹*y,by simp⟩, Or.inl ⟨y*↑u⁻¹,by simp⟩⟩
    by_cases b : res t y ≠ 0
    · obtain ⟨u,rfl⟩ := unit t b
      exact ⟨Or.inr ⟨↑u⁻¹*x,by simp⟩, Or.inr ⟨x*↑u⁻¹,by simp⟩⟩
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := factor t (not_ne_iff.mp a)
    obtain ⟨⟨e,he⟩,⟨f,hf⟩⟩ := factor t (not_ne_iff.mp b)
    constructor
    · rw [hc,degMul t (hc ▸ hx),degZ] at h
      rw [hc,he]
      rcases (ih (degree t c) (by omega) c e le_rfl).1 with ⟨u,rfl⟩|⟨u,rfl⟩
      · exact Or.inl ⟨u,(mul_assoc _ _ _).symm⟩
      · exact Or.inr ⟨u,(mul_assoc _ _ _).symm⟩
    · rw [hd,degMul t (hd ▸ hx),degZ] at h
      rw [hd,hf]
      rcases (ih (degree t d) (by omega) d f le_rfl).2 with ⟨u,rfl⟩|⟨u,rfl⟩
      · exact Or.inl ⟨u,mul_assoc _ _ _⟩
      · exact Or.inr ⟨u,mul_assoc _ _ _⟩

end SkewPair
end
