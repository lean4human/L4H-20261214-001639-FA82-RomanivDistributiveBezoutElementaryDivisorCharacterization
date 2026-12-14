import SkewOrder
import Mathlib.RingTheory.Valuation.ValuationSubring

noncomputable section
namespace SkewPair
variable {K : Type} [Field K] (t : Twist K) (V : ValuationSubring K)

def restriction := V.toSubring.comap (res t)
abbrev D := ↥(restriction t V)

theorem inverse_out (x : B t) (h : x ∉ restriction t V) :
    ∃ y ∈ restriction t V, x*y = 1 ∧ y*x = 1 := by
  change res t x ∉ V at h
  have hn : res t x ≠ 0 := fun e => h (e.symm ▸ V.zero_mem)
  obtain ⟨u,rfl⟩ := unit t hn
  refine ⟨↑u⁻¹,?_,u.mul_inv,u.inv_mul⟩
  change res t ↑u⁻¹ ∈ V
  have eq : res t ↑u⁻¹ = (res t ↑u)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, Units.inv_mul,map_one]
  rw [eq]
  exact (V.mem_or_inv_mem _).resolve_left h

theorem total (x y : D t V) :
    ((∃ u, y = x*u) ∨ ∃ u, x = y*u) ∧ ((∃ u, y = u*x) ∨ ∃ u, x = u*y) := by
  have hr (a b : D t V) (u : B t) (e : a.val = b.val*u) :
      (∃ v, a = b*v) ∨ ∃ v, b = a*v := by
    by_cases h : u ∈ restriction t V
    · exact Or.inl ⟨⟨u,h⟩,Subtype.ext e⟩
    obtain ⟨v,hv,h1,_⟩ := inverse_out t V u h
    exact Or.inr ⟨⟨v,hv⟩,Subtype.ext (show b.val = a.val*v by rw [e,mul_assoc,h1,mul_one])⟩
  have hl (a b : D t V) (u : B t) (e : a.val = u*b.val) :
      (∃ v, a = v*b) ∨ ∃ v, b = v*a := by
    by_cases h : u ∈ restriction t V
    · exact Or.inl ⟨⟨u,h⟩,Subtype.ext e⟩
    obtain ⟨v,hv,_,h1⟩ := inverse_out t V u h
    exact Or.inr ⟨⟨v,hv⟩,Subtype.ext (show b.val = v*a.val by rw [e,← mul_assoc,h1,one_mul])⟩
  obtain ⟨r,l⟩ := comparable t _ x.val y.val le_rfl
  constructor
  · rcases r with ⟨u,h⟩|⟨u,h⟩
    · exact hr y x u h
    · exact (hr x y u h).symm
  · rcases l with ⟨u,h⟩|⟨u,h⟩
    · exact hl y x u h
    · exact (hl x y u h).symm
end SkewPair
end
