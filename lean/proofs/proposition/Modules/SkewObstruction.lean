import SkewMatrixLead

noncomputable section
namespace SkewPair
open Matrix PowerSeries
variable {K : Type} [Field K] (t : Twist K) (V : ValuationSubring K)

theorem coeffNZ (P Q : (Mat (D t V))ˣ) (d : ℕ → D t V)
    (h : P.val * testM t V * Q.val =
      fun i j => if i.val = j.val then d i.val else 0) :
    rho t V (d 0) = 0 ∧ rho t V (d 1) = 0 ∧
      beta t V (d 0) ≠ 0 ∧ beta t V (d 1) ≠ 0 := by
  have h0 := rhoZero t V P.val Q.val 0 0
  have h1 := rhoZero t V P.val Q.val 1 1
  rw [h] at h0 h1
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (betaUnit t V P Q)
  rw [h,Matrix.det_fin_two] at hu
  refine ⟨by simpa using h0,by simpa using h1,?_⟩
  simpa [Matrix.map,mul_ne_zero_iff] using hu.ne_zero

def liftV (x : K) (h : x ∈ V) : D t V :=
  ⟨pk t (C x) 0,show res t (pk t (C x) 0) ∈ V by rw [res_pk,constantCoeff_C]; exact h⟩

theorem rhoLift (x : K) (h : x ∈ V) : rho t V (liftV t V x h) = x :=
  PowerSeries.constantCoeff_C x

def Moves : Prop := ∀ z : K, z ≠ 0 → ∃ x ∈ V, z * t.σ x ∉ V

theorem impossible (hm : Moves t V) (P Q : (Mat (D t V))ˣ) (d : ℕ → D t V)
    (h : P.val * testM t V * Q.val =
      fun i j => if i.val = j.val then d i.val else 0)
    (hd : ∀ s : D t V, ∃ y, d 1 * s = y * d 0) : False := by
  obtain ⟨h0,h1,b0,b1⟩ := coeffNZ t V P Q d h
  obtain ⟨x,hx,hout⟩ := hm _ (div_ne_zero b1 b0)
  obtain ⟨y,hy⟩ := hd (liftV t V x hx)
  have he := congrArg (beta t V) hy
  rw [betaMul,betaMul,rhoLift,h0,h1,map_zero,zero_mul,mul_zero,zero_add,add_zero] at he
  apply hout
  rw [div_mul_eq_mul_div,he,mul_div_cancel_right₀ _ b0]
  exact y.property

theorem noncomm (hm : Moves t V) : ∃ a b : D t V, a*b ≠ b*a := by
  obtain ⟨x,hx,hout⟩ := hm 1 one_ne_zero
  refine ⟨tau t V,liftV t V x hx,?_⟩
  intro e
  have he := congrArg (beta t V) e
  rw [betaMul,betaMul,rhoLift,rhoTau,betaTau,map_zero,zero_mul,mul_zero,
    zero_add,add_zero,one_mul,mul_one] at he
  exact hout (by rw [one_mul,he]; exact hx)

end SkewPair
end
