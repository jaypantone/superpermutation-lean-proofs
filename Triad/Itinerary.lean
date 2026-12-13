import Triad.Complement

/-! Close a list of walks while keeping the original row occurrences
distinguished. Empty walks cost nothing and need no closing rows. -/
namespace Barrier.Assemble
open SuperpermutationUpperBound

structure Leg (α : Type) where
  start : List α
  rows : List (Passage.Row α)
  stop : List α
  openEnd : Bool

variable {α : Type} {a : List α} {s : α} {L : Leg α} {ls : List (Leg α)}

def Leg.Legal (a : List α) (L : Leg α) :=
  L.start.Perm a ∧ Passage.Walk L.start L.rows L.stop ∧ (L.openEnd=false → L.stop=L.start)

def events (ls : List (Leg α)) := ls.flatMap Leg.rows
def unjoined (ls : List (Leg α)) := (ls.map (fun L => L.openEnd.toNat)).sum

theorem Leg.finish (g : lawful a s) (p : L.Legal a) :
    ∃ t : Rows α, BasedOn a s t ∧ Closed (L.rows.map (emitRow s)++t) 1 ∧
      t.length≤2*a.length*(a.length-1)*L.openEnd.toNat ∧ tax t=0 := by
  obtain ⟨u,v,h⟩ := p
  by_cases n : L.rows=[]
  · exact ⟨[],by simp [BasedOn],by simp [n];exact Closed.nil.mono (by decide),
      Nat.zero_le _,rfl⟩
  cases e : L.openEnd with
  | false =>
    rw [h e] at v
    exact ⟨[],by simp [BasedOn],by rw [List.append_nil];exact Closed.one ((walk_chain s v).closed (by simp [n])),Nat.zero_le _,rfl⟩
  | true =>
    obtain ⟨t,b,c,l,f⟩ := closure g v u n
    exact ⟨t,b,Closed.one c,by simpa using l,f⟩

theorem event_base (g : lawful a s) (h : ∀ L∈ls, L.Legal a) :
    BasedOn a s ((events ls).map (emitRow s)) := by
  intro t m
  obtain ⟨x,y,rfl⟩ := List.mem_map.mp m
  obtain ⟨L,v,w⟩ := List.mem_flatMap.mp y
  obtain ⟨u,p,_⟩ := h L v
  exact walk_base p g u _ (List.mem_map_of_mem w)

theorem event_bill (g : lawful a s) (h : ∀ L∈ls, L.Legal a) :
    tax ((events ls).map (emitRow s))=((events ls).map Prod.snd).sum := by
  induction ls with
  | nil => rfl
  | cons L ls ih =>
    obtain ⟨e,p,_⟩ := h _ List.mem_cons_self
    rw [show events (L::ls)=L.rows++events ls from List.flatMap_cons,List.map_append,List.map_append,
      tax_append,List.sum_append,walk_bill p (by rw [e.length_eq];exact g.1),
      ih (fun _ m => h _ (List.mem_cons_of_mem _ m))]

theorem finish_legs (g : lawful a s) (h : ∀ L∈ls, L.Legal a) :
    ∃ t : Rows α, BasedOn a s t ∧ Closed ((events ls).map (emitRow s)++t) ls.length ∧
      t.length≤2*a.length*(a.length-1)*unjoined ls ∧ tax t=0 := by
  induction ls with
  | nil => exact ⟨[],by simp [BasedOn],Closed.nil,Nat.zero_le _,rfl⟩
  | cons L ls ih =>
    obtain ⟨t,b,c,l,f⟩ := L.finish g (h _ List.mem_cons_self)
    obtain ⟨u,d,e,q,z⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    refine ⟨_,base_add b d,?_,?_,by rw [tax_append,f,z]⟩
    · rw [show events (L::ls)=L.rows++events ls from List.flatMap_cons,List.map_append,
        List.length_cons,Nat.add_comm]
      apply (c.append e).perm
      simp only [List.append_assoc]
      exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)
    rw [List.length_append,show unjoined (L::ls)=L.openEnd.toNat+unjoined ls by simp [unjoined],
      Nat.mul_add]
    exact Nat.add_le_add l q

end Barrier.Assemble

