import SkewObstruction
import Mathlib.FieldTheory.RatFunc.Valuation
open RatFunc
noncomputable section
namespace SkewPair
abbrev F := RatFunc ℚ
def substX : Polynomial ℚ →+* F := (Polynomial.aeval (R := ℚ) (X⁻¹ : F)).toRingHom

theorem goodSub : nonZeroDivisors (Polynomial ℚ) ≤
    Submonoid.comap substX (nonZeroDivisors F) := by
  have ht : Transcendental ℚ (X⁻¹ : F) := by
    intro h
    have he := h.inv
    rw [inv_inv] at he
    have hX := RatFunc.transcendental_X (K := ℚ)
    exact hX (by convert he using 1 <;> exact Subsingleton.elim _ _)
  have hi : Function.Injective substX := transcendental_iff_injective.mp ht
  intro p hp
  exact mem_nonZeroDivisors_iff_ne_zero.mpr ((map_ne_zero_iff substX hi).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hp))

def invX : F →+* F := RatFunc.liftRingHom substX goodSub

theorem invX_X : invX X = X⁻¹ := by
  rw [invX,RatFunc.liftRingHom_X]
  simp [substX]

theorem invX_twice : Function.Involutive invX := by
  have h : invX.comp invX = RingHom.id F := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial ℚ))
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, RingHom.id_apply,RatFunc.algebraMap_C]
      have hc : invX (C r) = C r := by
        rw [invX, liftRingHom_C]
        simp [substX,← RatFunc.algebraMap_eq_C]
      rw [hc,hc]
    · simp [RatFunc.algebraMap_X,invX_X]
  exact fun x => DFunLike.congr_fun h x

def flipX : Twist F := ⟨invX,invX_twice⟩

open scoped Classical in
def atInf : ValuationSubring F := (RatFunc.inftyValuation ℚ).valuationSubring

open scoped Classical in
theorem belongs (z : F) (hz : z ≠ 0) : z ∈ atInf ↔ z.intDegree ≤ 0 := by
  rw [atInf,Valuation.mem_valuationSubring_iff,RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation_of_nonzero _ hz,← WithZero.exp_zero,WithZero.exp_le_exp]

theorem intDegreePow (n : ℕ) : ((X : F)^n).intDegree = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,intDegree_mul (pow_ne_zero _ X_ne_zero) X_ne_zero,ih,intDegree_X]
    simp

theorem moves : Moves flipX atInf := by
  intro z hz
  let n := (-z.intDegree).toNat + 1
  have hn : (X : F)^n ≠ 0 := pow_ne_zero _ X_ne_zero
  refine ⟨((X : F)^n)⁻¹,?_,?_⟩
  · rw [belongs _ (inv_ne_zero hn),intDegree_inv,intDegreePow]
    omega
  · change z * invX _ ∉ atInf
    rw [map_inv₀,map_pow,invX_X,inv_pow,inv_inv,belongs _ (mul_ne_zero hz hn),
      intDegree_mul hz hn,intDegreePow]
    unfold n
    omega

end SkewPair
end
