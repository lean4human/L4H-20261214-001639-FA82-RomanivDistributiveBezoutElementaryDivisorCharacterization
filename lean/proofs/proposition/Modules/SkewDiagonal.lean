import SkewFullMatrix

namespace SkewPair
open Matrix
variable {R : Type*} [Ring R]

def NC (a : R) : Prop :=
  ∃ (H : R) (U V : Rˣ), a = H + U.val ∧ H * V.val * H = H ∧ H ≠ 0 ∧ ¬ IsUnit H

theorem diagonalNC [Nontrivial R] (d : R) : NC (!![1,0;0,d] : Mat R) := by
  let h : Mat R := !![1,1;-1,-1]
  let u : (Mat R)ˣ := ⟨!![0,-1;1,d+1],!![d+1,1;-1,0],
    by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two],
    by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  let v : (Mat R)ˣ := ⟨!![-1,-1;0,-1],!![-1,1;0,-1],
    by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two],
    by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hn : h ≠ 0 := by
    intro e
    exact one_ne_zero (show (1 : R) = 0 from congrArg (fun m : Mat R => m 0 0) e)
  refine ⟨h,u,v,?_,?_,hn,?_⟩
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h,u]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h,v, Matrix.mul_apply, Fin.sum_univ_two]
  · intro hu
    have hz : h*h = 0 := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [h,Matrix.mul_apply, Fin.sum_univ_two]
    exact (hu.mul hu).ne_zero hz

theorem translate (p q : Rˣ) {a : R} (h : NC a) : NC (↑p * a * ↑q) := by
  obtain ⟨r,u,v,rfl,hr,hn,hu⟩ := h
  refine ⟨↑p*r*↑q,p*u*q,q⁻¹*v*p⁻¹,?_,?_,?_,?_⟩
  · simp [mul_add,add_mul]
  · simp only [Units.val_mul,mul_assoc,Units.inv_mul_cancel_left,Units.mul_inv_cancel_left]
    rw [← mul_assoc (↑v : R) r,← mul_assoc r,← mul_assoc r]
    simp [hr,mul_assoc]
  · intro e
    have he := congrArg (fun x : R => ↑p⁻¹*x*↑q⁻¹) e
    exact hn (by simpa [mul_assoc] using he)
  · intro e
    have he := (p⁻¹.isUnit.mul e).mul q⁻¹.isUnit
    exact hu (by simpa [mul_assoc] using he)

end SkewPair
