import SkewChain

namespace SkewPair
open Matrix
variable {R : Type*} [Ring R] [IsDomain R]
theorem nonunit_add (h : LeftChain R) {a b : R} (ha : ¬ IsUnit a) (hb : ¬ IsUnit b) :
    ¬ IsUnit (a+b) := by
  rcases h a b with ⟨u,rfl⟩|⟨u,rfl⟩
  · intro hu
    have hv : IsUnit ((u+1)*b) := by simpa [add_mul] using hu
    exact hb (isUnit_of_mul_isUnit_right hv)
  · intro hu
    have hv : IsUnit ((1+u)*a) := by simpa [add_mul] using hu
    exact ha (isUnit_of_mul_isUnit_right hv)

theorem nonunit_sum (h : LeftChain R) {ι : Type*} (s : Finset ι) (f : ι → R)
    (hf : ∀ i, ¬ IsUnit (f i)) : ¬ IsUnit (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact nonunit_add h (hf i) ih

abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

theorem pivot (h : LeftChain R) (A : Mat R) (k : ℕ) (X Y : Fin k → Mat R)
    (eq : (∑ i, X i * A * Y i) = 1) : ∃ i j, IsUnit (A i j) := by
  by_contra! hn
  have he := congrArg (fun m : Mat R => m 0 0) eq
  simp only [Matrix.sum_apply,Matrix.one_apply_eq, Matrix.mul_apply] at he
  apply (nonunit_sum h _ _ _ (he.symm ▸ isUnit_one))
  intro i
  apply nonunit_sum h
  intro j hu
  have hv := isUnit_of_mul_isUnit_left hu
  apply nonunit_sum h _ _ _ hv
  intro l hw
  exact hn l j (isUnit_of_mul_isUnit_right hw)

end SkewPair
