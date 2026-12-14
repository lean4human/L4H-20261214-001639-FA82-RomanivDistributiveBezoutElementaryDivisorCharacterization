import Target
import SkewLift

open SkewPair

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have he := (h Big nc ⟨principal lhs, distrib lhs⟩ ⟨principal rhs, distrib rhs⟩).mpr
    (by
      intro A ha _
      obtain ⟨k,X,Y,e⟩ := ha
      exact fullNC lhs A k X Y e)
  obtain ⟨P,Q,d,eq,hd⟩ := he 2 2 witness
  apply obstruction P Q d eq
  intro s
  obtain ⟨x,y,_,hy⟩ := hd 0 (by decide) 1 s
  exact ⟨y,by simpa using hy⟩
