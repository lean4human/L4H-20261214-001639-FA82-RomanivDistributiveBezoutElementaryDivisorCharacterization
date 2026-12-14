import SkewPair
noncomputable section
namespace SkewPair
open PowerSeries Matrix
variable {K : Type} [Field K] (t : Twist K)
abbrev B := ↥(skew t ⊤)
def pk (a b : S K) : B t := ⟨pair t a b,a,b,by simp,rfl⟩
def z : B t := pk t 0 1

theorem rep (x : B t) : ∃ a b, x = pk t a b := by
  obtain ⟨a,b,_,h⟩ := x.property
  exact ⟨a,b,Subtype.ext h⟩

theorem prod (a b c d : S K) : pk t a b * pk t c d =
    pk t (a*c + X*b*starMap t d) (a*d + b*starMap t c) := Subtype.ext (product t a b c d)

def res : B t →+* K where
  toFun x := constantCoeff (x.val 0 0)
  map_zero' := by simp
  map_one' := by simp
  map_add' := by intros; simp
  map_mul' := by
    intro x y
    obtain ⟨a,b,rfl⟩ := rep t x
    obtain ⟨c,d,rfl⟩ := rep t y
    rw [prod]
    simp [pk,pair]

theorem res_pk (a b : S K) : res t (pk t a b) = constantCoeff a := rfl

theorem factor {x : B t} (h : res t x = 0) :
    (∃ u, x = z t * u) ∧ ∃ v, x = v * z t := by
  obtain ⟨a,b,rfl⟩ := rep t x
  rw [res_pk] at h
  obtain ⟨c,rfl⟩ := X_dvd_iff.mpr h
  exact ⟨⟨pk t (starMap t b) (starMap t c),by simp [z,prod,twice]⟩,
    pk t b c,by simp [z,prod]⟩
theorem pkOne : pk t 1 0 = 1 := by
  apply Subtype.ext
  change pair t 1 0 = 1
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pair]

theorem unit {x : B t} (h : res t x ≠ 0) : IsUnit x := by
  obtain ⟨a,b,rfl⟩ := rep t x
  rw [res_pk] at h
  let D := a * starMap t a - X * b * starMap t b
  have hn : constantCoeff D ≠ 0 := by
    have ht : t.σ (constantCoeff a) ≠ 0 := (map_ne_zero_iff _ t.σ.injective).mpr h
    have hs : constantCoeff (starMap t a) = t.σ (constantCoeff a) := by
      rw [← coeff_zero_eq_constantCoeff]
      exact coeff_map _ _ _
    simpa [D,hs] using mul_ne_zero h ht
  obtain ⟨u,hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)
  have he : D * (↑u⁻¹ : S K) = 1 := by rw [← hu,Units.mul_inv]
  have hp : pk t a b * pk t (starMap t a) (-b) = pk t D 0 := by
    rw [prod,twice]
    simp [D,sub_eq_add_neg,mul_comm]
  apply IsUnit.of_mul_eq_one (pk t (starMap t a) (-b) * pk t (↑u⁻¹) 0)
  rw [← mul_assoc,hp,prod]
  simpa [he] using pkOne t

end SkewPair
end
