import SkewField
import Mathlib.Algebra.Ring.ULift
namespace SkewPair
noncomputable section
universe u

theorem transfer {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) (h : LeftChain S) :
    LeftChain R := by
  intro a b
  rcases h (e a) (e b) with ⟨v,hv⟩|⟨v,hv⟩
  · exact Or.inl ⟨e.symm v,e.injective (by rw [map_mul,e.apply_symm_apply,hv])⟩
  · exact Or.inr ⟨e.symm v,e.injective (by rw [map_mul,e.apply_symm_apply,hv])⟩

abbrev Base := D flipX atInf
abbrev Big := ULift.{u} Base
abbrev down : Big.{u} ≃+* Base := ULift.ringEquiv

instance : IsDomain Big.{u} := Function.Injective.isDomain down.{u} down.{u}.injective

theorem lhs : LeftChain Big.{u} := transfer down (leftD _ _)
theorem rhs : LeftChain (MulOpposite Big.{u}) :=
  transfer (RingEquiv.op down) (rightD _ _)

theorem nc : ∃ a b : Big.{u}, a*b ≠ b*a := by
  obtain ⟨a,b,h⟩ := noncomm flipX atInf moves
  exact ⟨down.symm a,down.symm b,fun e => h (by simpa using congrArg down e)⟩

def witness : Mat Big.{u} := down.symm.mapMatrix (testM flipX atInf)

theorem obstruction (P Q : (Mat Big.{u})ˣ) (d : ℕ → Big.{u})
    (h : P.val * witness * Q.val = fun i j => if i.val = j.val then d i.val else 0)
    (hd : ∀ s, ∃ y, d 1 * s = y * d 0) : False := by
  let e : Mat Big.{u} ≃+* Mat Base := down.mapMatrix
  obtain ⟨p,hp⟩ := P.isUnit.map e
  obtain ⟨q,hq⟩ := Q.isUnit.map e
  apply impossible flipX atInf moves p q (fun n => down (d n))
  · have hw : e witness = testM flipX atInf := by
      apply Matrix.ext
      intro i j
      exact down.{u}.apply_symm_apply (testM flipX atInf i j)
    have he := congrArg e h
    rw [map_mul,map_mul,hw,← hp,← hq] at he
    rw [he]
    apply Matrix.ext
    intro i j
    change down (if i.val = j.val then d i.val else 0) =
      (if i.val = j.val then down (d i.val) else 0)
    split
    · rfl
    · exact map_zero _
  · intro s
    obtain ⟨y,hy⟩ := hd (down.symm s)
    exact ⟨down y,by simpa using congrArg down hy⟩
end
end SkewPair
