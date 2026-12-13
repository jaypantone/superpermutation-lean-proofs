import Triad.FullTurns

namespace Barrier.Lift
open Assemble Passage
variable {α : Type} {o x a b y : α} {P R Q : List α} {r : Row α}

theorem Face.extend (e : Face P a R b y (x::Q) r) :
    Face P a (R++[y]) b x Q r := by
  obtain ⟨c,U,V,rfl,h⟩ := e
  exact ⟨c,U,V++[y],List.append_assoc _ _ _,by simpa [showTurn] using h⟩

structure Turns (P : List α) (a : α) (R : List α) (b x : α) (Q : List α)
    (t : List (Row α)) : Prop where
  walk : Walk ((Q++P)++[a]++R++[b,x]) t (R++[x]++(Q++P)++[b,a])
  size : t.length=R.length+1
  once : t.Pairwise Different
  shows : ∀ r∈t, Face P a R b x Q r

theorem turns (p : rooted o P) (d : ready (frame P a R b Q) x) : ∃ t, Turns P a R b x Q t := by
  induction R using List.reverseRecOn generalizing x Q with
  | nil =>
    refine ⟨[((Q++P)++[a]++[]++[b,x],2)],?_,rfl,by simp,?_⟩
    · simpa using Walk.push (Step.turn (Q++P) a b x) (.stop _)
    intro r m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨rfl,[],[],rfl,view ..⟩
  | append_singleton R y ih =>
    have e : ready (frame P a R b (x::Q)) y := by
      have f : (x::frame P a (R++[y]) b Q).Perm (y::frame P a R b (x::Q)) := by
        have h : (frame P a (R++[y]) b Q).Perm (y::frame P a R b Q) := by
          simpa [frame] using (List.perm_middle (l₁:=P++[a]++R) (l₂:=b::Q) (a:=y))
        have g : (frame P a R b (x::Q)).Perm (x::frame P a R b Q) := by
          simpa [frame] using (List.perm_middle (l₁:=P++[a]++R++[b]) (l₂:=Q) (a:=x))
        exact (h.cons x).trans ((List.Perm.swap y x _).trans (g.symm.cons y))
      exact f.nodup_iff.mp d
    obtain ⟨t,w,l,u,k⟩ := ih e
    have z : Walk (x::((Q++P)++[a]++R++[b,y])) t
        ((R++[y])++[x]++(Q++P)++[b,a]) := by simpa using w
    let W := (Q++P)++[a]++(R++[y])++[b,x]
    have s : Step W 2 (x::((Q++P)++[a]++R++[b,y])) := by
      simpa [W] using Step.turn ((Q++P)++[a]++R) y b x
    refine ⟨_,.push s z,by simp [l],List.pairwise_cons.mpr ⟨?_,u⟩,?_⟩
    · intro r m clash
      obtain ⟨_,U,V,h,c⟩ := k r m
      have nd := (turn_perm P a (R++[y]) b [] x Q).nodup_iff.mpr (by rw [List.append_nil];exact d)
      have g : List.IsRotated W r.1 := clash
      have j := (view P a (R++[y]) b x Q).trans (g.trans c.symm)
      have eq := (p.append _).eq (p.append _) nd j
      have e' : showTurn P a (R++[y]) b [] x Q=showTurn P a U b (V++[y]) x Q := by
        simpa [showTurn] using eq
      have := (face_unique nd e').2.2.1
      simp at this
    intro r m
    rcases List.mem_cons.mp m with rfl|n
    · exact ⟨rfl,R++[y],[],by simp,view ..⟩
    exact (k r n).extend

end Barrier.Lift

