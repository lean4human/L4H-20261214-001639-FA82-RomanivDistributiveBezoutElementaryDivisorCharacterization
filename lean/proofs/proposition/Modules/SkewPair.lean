import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
namespace SkewPair
open PowerSeries Matrix
variable {K : Type} [Field K]

structure Twist (K : Type) [Field K] where
  σ : K →+* K
  inv : Function.Involutive σ

variable (t : Twist K)
abbrev S (K : Type) [Field K] := PowerSeries K
abbrev M (K : Type) [Field K] := Matrix (Fin 2) (Fin 2) (S K)

def starMap := PowerSeries.map t.σ

theorem twice (a : S K) : starMap t (starMap t a) = a := by
  ext n
  simp [starMap, coeff_map, t.inv (coeff n a)]

def pair (a b : S K) : M K :=
  !![a,b; X * starMap t b,starMap t a]

theorem product (a b c d : S K) :
    pair t a b * pair t c d =
      pair t (a*c + X*b*starMap t d) (a*d + b*starMap t c) := by
  have hx : starMap t X = X := PowerSeries.map_X _
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [pair, Matrix.mul_apply, Fin.sum_univ_two, hx, twice] <;> ring

def skew (V : Subring K) : Subring (M K) where
  carrier := {x | ∃ a b, constantCoeff a ∈ V ∧ x = pair t a b}
  zero_mem' := by
    refine ⟨0,0,by simp,?_⟩
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [pair]
  one_mem' := by
    refine ⟨1,0,by simp,?_⟩
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [pair]
  add_mem' := by
    rintro _ _ ⟨a,b,ha,rfl⟩ ⟨c,d,hc,rfl⟩
    refine ⟨a+c,b+d,by rw [map_add]; exact V.add_mem ha hc,?_⟩
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [pair,mul_add]
  neg_mem' := by
    rintro _ ⟨a,b,ha,rfl⟩
    refine ⟨-a,-b,by rw [map_neg]; exact V.neg_mem ha,?_⟩
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [pair]
  mul_mem' := by
    rintro _ _ ⟨a,b,ha,rfl⟩ ⟨c,d,hc,rfl⟩
    refine ⟨_,_,?_,product t a b c d⟩
    simpa using V.mul_mem ha hc

theorem ord (a : S K) : (starMap t a).order = a.order := by
  have h : ∀ b : S K, b.order ≤ (starMap t b).order := fun b => le_order_map t.σ
  exact le_antisymm ((h _).trans_eq (congrArg PowerSeries.order (twice t a))) (h a)

theorem nonsingular (a b : S K) (h : (pair t a b).det = 0) : a = 0 ∧ b = 0 := by
  rw [Matrix.det_fin_two] at h
  change a * starMap t a - b * (X * starMap t b) = 0 at h
  have he := congrArg PowerSeries.order (sub_eq_zero.mp h)
  rw [order_mul, order_mul, order_mul, order_X, ord, ord] at he
  by_cases ha : a = 0
  · simp [ha] at he
    exact ⟨ha,by simpa [order_eq_top] using he.symm⟩
  by_cases hb : b = 0
  · simp [hb,order_eq_top,ha] at he
  have ha' := order_eq_top.not.mpr ha
  have hb' := order_eq_top.not.mpr hb
  have hh := congrArg ENat.toNat he
  rw [ENat.toNat_add ha' ha', ENat.toNat_add hb' (by simp [hb']),
    ENat.toNat_add (by simp) hb', ENat.toNat_one] at hh
  omega

variable (V : Subring K)

theorem zeroOfDet (m : skew t V) (h : m.val.det = 0) : m = 0 := by
  obtain ⟨a,b,_,hm⟩ := m.property
  rw [hm] at h
  obtain ⟨rfl,rfl⟩ := nonsingular t a b h
  apply Subtype.ext
  rw [hm]
  change pair t 0 0 = 0
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pair]

instance : NoZeroDivisors (skew t V) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro x y h
    have he : x.val * y.val = 0 := congrArg Subtype.val h
    have hd := congrArg Matrix.det he
    rw [Matrix.det_mul,Matrix.det_zero] at hd
    exact (mul_eq_zero.mp hd).imp (zeroOfDet t V x) (zeroOfDet t V y)

instance : IsDomain (skew t V) := NoZeroDivisors.to_isDomain _

end SkewPair
end
