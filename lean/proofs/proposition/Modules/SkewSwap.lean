import SkewPivot

namespace SkewPair
open Matrix
variable {R : Type*} [Ring R] [IsDomain R]

def flipUnit (R : Type*) [Ring R] : (Mat R)ˣ :=
  ⟨!![0,1;1,0],!![0,1;1,0],
    by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two],
    by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

def move (R : Type*) [Ring R] (i : Fin 2) : (Mat R)ˣ :=
  if i = 0 then 1 else flipUnit R

theorem toCorner (A : Mat R) (i j : Fin 2) :
    ((move R i).val * A * (move R j).val) 0 0 = A i j := by
  fin_cases i <;> fin_cases j <;>
    simp [move,flipUnit, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

theorem anyPivot (A : Mat R) (i j : Fin 2) (h : IsUnit (A i j)) : NC A := by
  rw [← toCorner A i j] at h
  have e := translate (move R i)⁻¹ (move R j)⁻¹ (atZero _ h)
  simpa [mul_assoc] using e

theorem fullNC (h : LeftChain R) (A : Mat R) (k : ℕ) (X Y : Fin k → Mat R)
    (eq : (∑ i, X i * A * Y i) = 1) : NC A := by
  obtain ⟨i,j,hu⟩ := pivot h A k X Y eq
  exact anyPivot A i j hu

end SkewPair
