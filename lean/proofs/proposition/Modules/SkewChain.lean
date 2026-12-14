import SkewRestricted
import Mathlib.LinearAlgebra.Span.Basic

namespace SkewPair
variable {R : Type*} [Ring R]

def LeftChain (R : Type*) [Ring R] : Prop :=
  ∀ a b : R, (∃ u, a = u*b) ∨ ∃ u, b = u*a

theorem linear (h : LeftChain R) (I J : Submodule R R) : I ≤ J ∨ J ≤ I := by
  by_cases e : I ≤ J
  · exact Or.inl e
  obtain ⟨x,hx,hj⟩ := Set.not_subset.mp e
  right
  intro y hy
  rcases h x y with ⟨u,rfl⟩|⟨u,rfl⟩
  · exact False.elim (hj (J.smul_mem u hy))
  · exact I.smul_mem u hx

theorem principal (h : LeftChain R) (s : Finset R) : ∃ a : R,
    Submodule.span R (↑s : Set R) = Submodule.span R ({a} : Set R) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨a,ha⟩ := ih
    rw [Finset.coe_insert, Submodule.span_insert,ha]
    rcases linear h (Submodule.span R ({x} : Set R)) (Submodule.span R ({a} : Set R)) with e|e
    · exact ⟨a,sup_eq_right.mpr e⟩
    · exact ⟨x,sup_eq_left.mpr e⟩

theorem distrib (h : LeftChain R) (I J K : Submodule R R) :
    I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K) := by
  rcases linear h J K with e | e
  · rw [sup_eq_right.mpr e, sup_eq_right.mpr (inf_le_inf_left I e)]
  · rw [sup_eq_left.mpr e, sup_eq_left.mpr (inf_le_inf_left I e)]
variable {K : Type} [Field K] (t : Twist K) (V : ValuationSubring K)

theorem leftD : LeftChain (D t V) := fun a b => (total t V b a).2

theorem rightD : LeftChain (MulOpposite (D t V)) := by
  intro a b
  rcases (total t V b.unop a.unop).1 with ⟨u,h⟩|⟨u,h⟩
  · exact Or.inl ⟨MulOpposite.op u, congrArg MulOpposite.op h⟩
  · exact Or.inr ⟨MulOpposite.op u, congrArg MulOpposite.op h⟩

end SkewPair
