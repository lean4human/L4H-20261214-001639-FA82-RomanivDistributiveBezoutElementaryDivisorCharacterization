import SkewLead
namespace SkewPair
open Matrix
noncomputable section
variable {K : Type} [Field K] (t : Twist K) (V : ValuationSubring K)

def testM : Mat (D t V) := Matrix.diagonal fun _ => tau t V

theorem rhoZero (P Q : Mat (D t V)) (i j : Fin 2) :
    rho t V ((P * testM t V * Q) i j) = 0 := by
  have hz : (rho t V).mapMatrix (testM t V) = 0 := by
    apply Matrix.ext
    intro a b
    by_cases h : a = b <;> simp [testM, Matrix.diagonal_apply,h,rhoTau]
  change (rho t V).mapMatrix (P * testM t V * Q) i j = 0
  rw [map_mul,map_mul,hz,mul_zero,zero_mul]
  rfl

theorem betaEq (P Q : Mat (D t V)) :
    (P * testM t V * Q).map (beta t V) =
      (rho t V).mapMatrix P * (t.σ.comp (rho t V)).mapMatrix Q := by
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply,Matrix.mul_apply,Matrix.mul_apply]
  simp [testM,Matrix.mul_diagonal,betaMul,rhoTau,betaTau]

theorem betaUnit (P Q : (Mat (D t V))ˣ) :
    IsUnit ((P.val * testM t V * Q.val).map (beta t V)) := by
  rw [betaEq]
  exact (P.isUnit.map _).mul (Q.isUnit.map _)

end
end SkewPair
