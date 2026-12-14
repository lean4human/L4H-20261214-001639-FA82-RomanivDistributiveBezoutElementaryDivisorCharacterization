import SkewDiagonal
namespace SkewPair
open Matrix
variable {R : Type*} [Ring R] [Nontrivial R]

def low (a : Rˣ) (c : R) : (Mat R)ˣ := ⟨!![↑a,0;c,1],!![↑a⁻¹,0;-c*↑a⁻¹,1],
    by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two,mul_assoc],
    by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two,mul_assoc]⟩
def high (a : Rˣ) (b : R) : (Mat R)ˣ := ⟨!![1,↑a⁻¹*b;0,1],!![1,-(↑a⁻¹*b);0,1],
    by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two],
    by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
theorem atZero (A : Mat R) (ha : IsUnit (A 0 0)) : NC A := by
  obtain ⟨a,h⟩ := ha
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  let p := low a c
  let q := high a b
  have he : A = ↑p * !![1,0;0,d-c*(↑a⁻¹*b)] * ↑q := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [p,q,low,high,b,c,d,Matrix.mul_apply, Fin.sum_univ_two,← h]
  rw [he]
  exact translate p q (diagonalNC _)

end SkewPair
