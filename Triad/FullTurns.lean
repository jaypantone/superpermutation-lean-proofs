import Triad.FullSlides

/-! Split the intervening letters at the resident actually being
passed by the turn sequence. In a rooted word the three distinguished
symbols determine both parts of the split. -/
namespace Barrier.Lift
open Assemble Passage
variable {α : Type} {o x a b : α} {P R Q H U V : List α} {r : Row α}

def frame (P : List α) (a : α) (R : List α) (b : α) (Q : List α) :=
  P++a::(R++b::Q)

def showTurn (P : List α) (a : α) (U : List α) (b : α) (V : List α) (x : α) (Q : List α) :=
  P++a::(U++b::(V++x::Q))

def Face (P : List α) (a : α) (R : List α) (b x : α) (Q : List α) (r : Row α) :=
  r.2=2 ∧ ∃ U V, R=U++V ∧ List.IsRotated (showTurn P a U b V x Q) r.1

theorem turn_perm (P : List α) (a : α) (U : List α) (b : α) (V : List α) (x : α) (Q : List α) :
    (showTurn P a U b V x Q).Perm (x::frame P a (U++V) b Q) := by
  have e : (U++b::(V++x::Q)).Perm (U++(V++b::x::Q)) :=
    List.Perm.append_left _ List.perm_middle.symm
  refine (List.Perm.append_left P (List.Perm.cons a e)).trans ?_
  simpa [frame] using (List.perm_middle (l₁:=P++[a]++U++V++[b]) (l₂:=Q) (a:=x))

theorem face_unique {P' U' V' Q' : List α}
    (p : (showTurn P a U b V x Q).Nodup)
    (e : showTurn P a U b V x Q=showTurn P' a U' b V' x Q') :
    P=P' ∧ U=U' ∧ V=V' ∧ Q=Q' := by
  obtain ⟨y,t⟩ := Gap.same_deletion e p
  have h := (List.nodup_cons.mp (List.Nodup.of_append_right p)).2
  obtain ⟨u,z⟩ := Gap.same_deletion t h
  have g := (List.nodup_cons.mp h.of_append_right).2
  exact ⟨y,u,Gap.same_deletion z g⟩

theorem Face.original {P' R' Q' : List α} {s : Row α} (p : rooted o P) (h : rooted o P')
    (d : ready (frame P a R b Q) x) (f : Face P a R b x Q r) (g : Face P' a R' b x Q' s)
    (z : List.IsRotated r.1 s.1) : P=P' ∧ R=R' ∧ Q=Q' := by
  obtain ⟨_,U,V,rfl,u⟩ := f
  obtain ⟨_,U',V',rfl,v⟩ := g
  have n := (turn_perm P a U b V x Q).nodup_iff.mpr d
  have eq := (p.append _).eq (h.append _) n (u.trans (z.trans v.symm))
  obtain ⟨y,i,j,t⟩ := face_unique n eq
  exact ⟨y,by rw [i,j],t⟩

def first (P : List α) := P.length+1
def second (P R : List α) := P.length+R.length+2

theorem before (P : List α) (a : α) (R : List α) (b x : α) (Q : List α) :
    base (frame P a R b Q) x (second P R)=(Q++P)++[a]++R++[b,x] := by
  let T := P++[a]++R++[b]
  rw [base,show frame P a R b Q=T++Q by simp [T,frame],
    show second P R=T.length by simp [second,T];omega,List.rotate_append_length_eq]
  simp [T]

theorem after (P : List α) (a : α) (R : List α) (b x : α) (Q : List α) :
    base (frame P b R x Q) a (first P)=R++[x]++(Q++P)++[b,a] := by
  rw [base,show frame P b R x Q=(P++[b])++(R++x::Q) by simp [frame],
    show first P=(P++[b]).length by simp [first],List.rotate_append_length_eq]
  simp

theorem view (P : List α) (a : α) (R : List α) (b x : α) (Q : List α) :
    List.IsRotated (showTurn P a R b [] x Q) ((Q++P)++[a]++R++[b,x]) := by
  simpa [showTurn] using (List.isRotated_append (l:=P++[a]++R++[b,x]) (l':=Q))

end Barrier.Lift

