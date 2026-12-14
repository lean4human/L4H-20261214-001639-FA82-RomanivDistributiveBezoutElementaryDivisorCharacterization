import SkewSwap
noncomputable section
namespace SkewPair
open PowerSeries Matrix
variable {K : Type} [Field K] (t : Twist K) (V : ValuationSubring K)

def rho : D t V →+* K := (res t).comp (restriction t V).subtype

def beta : D t V →+ K where
  toFun x := constantCoeff (x.val.val 0 1)
  map_zero' := by simp
  map_add' := by intros; simp

theorem betaMul (x y : D t V) :
    beta t V (x*y) = rho t V x * beta t V y + beta t V x * t.σ (rho t V y) := by
  change constantCoeff ((x.val*y.val).val 0 1) = res t x.val * constantCoeff (y.val.val 0 1) +
    constantCoeff (x.val.val 0 1) * t.σ (res t y.val)
  obtain ⟨a,b,h⟩ := rep t x.val
  obtain ⟨c,d,g⟩ := rep t y.val
  rw [h,g,prod,res_pk,res_pk]
  change constantCoeff (a*d+b*starMap t c) = _
  rw [map_add,map_mul,map_mul]
  have hs : constantCoeff (starMap t c) = t.σ (constantCoeff c) := by
    rw [← coeff_zero_eq_constantCoeff]
    exact coeff_map _ _ _
  rw [hs]
  rfl

def tau : D t V := ⟨z t,show res t (z t) ∈ V by simp [z,res_pk]⟩

theorem rhoTau : rho t V (tau t V) = 0 := by
  change res t (z t) = 0
  simp [z,res_pk]

theorem betaTau : beta t V (tau t V) = 1 := by
  change constantCoeff (1 : S K) = 1
  exact map_one _

end SkewPair
end
