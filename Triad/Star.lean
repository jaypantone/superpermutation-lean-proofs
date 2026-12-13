import Triad.Chain

/-! Simulate a star transposition by rotating around the last letter,
changing the final pair at a row boundary and rotating back. This costs
at most k-1 full rows and incurs no charge. -/
namespace Barrier.Assemble
open SuperpermutationUpperBound
variable {α : Type} {a u v w : List α} {s x y : α} {c d : ℕ}

def Path (a : List α) (s : α) (u v : List α) (c : ℕ) :=
  ∀ _ : u.Perm a, v.Perm a ∧ ∃ L : Rows α, BasedOn a s L ∧
    Chain (Passage.head u) L (Passage.head v) ∧ L.length≤c ∧ tax L=0

namespace Path

theorem stay (a : List α) (s : α) (u : List α) :
    Path a s u u 0 :=
  fun h => ⟨h,[],by simp [BasedOn],.nil _,le_rfl,rfl⟩

theorem weaken (h : Path a s u v c) (l : c ≤ d) : Path a s u v d := by
  intro p
  obtain ⟨q,t,b,e,f,g⟩ := h p
  exact ⟨q,t,b,e,f.trans l,g⟩

theorem join (h : Path a s u v c) (g : Path a s v w d) : Path a s u w (c+d) := by
  intro p
  obtain ⟨q,t,b,e,f,r⟩ := h p
  obtain ⟨q',t',b',e',f',r'⟩ := g q
  exact ⟨q',_,base_add b b',e.append e',by rw [List.length_append];omega,by rw [tax_append,r,r']⟩

theorem free (a : List α) (s : α) (H : List α) (x y : α) :
    Path a s (H++[x,y]) (H++[y,x]) 0 := by
  intro p
  rw [Passage.pair_head,Passage.pair_head]
  exact ⟨((List.Perm.swap x y []).append_left H).trans p,[],by simp [BasedOn],.nil _,le_rfl,rfl⟩

theorem slide (g : lawful a s) (H V : List α) (x : α) :
    Path a s (H++V++[x]) (V++H++[x]) H.length := by
  intro p
  obtain ⟨t,r,l,w⟩ := Passage.slide_path H V x
  refine ⟨(walk_perm r).symm.trans p,_,walk_base r g p,walk_chain s r,by simp [l],?_⟩
  rw [walk_bill r (by rw [p.length_eq];exact g.1)]
  clear l r
  induction t with
  | nil => rfl
  | cons z t ih =>
    rw [List.map_cons,List.sum_cons,w _ List.mem_cons_self,zero_add]
    exact ih (fun v e => w _ (List.mem_cons_of_mem _ e))

theorem star (g : lawful a s) (H V : List α) (x y : α) :
    Path a s (H++x::(V++[y])) (H++y::(V++[x])) (a.length-1) := by
  have l : Path a s (H++x::(V++[y])) ((V++H)++[x,y]) (H++[x]).length := by
    simpa [List.append_assoc] using slide g (H++[x]) V y
  have r : Path a s ((V++H)++[y,x]) (H++y::(V++[x])) V.length := by
    simpa [List.append_assoc] using slide g V (H++[y]) x
  intro p
  refine ((l.join ((free a s (V++H) x y).join r)).weaken ?_) p
  rw [← p.length_eq]
  simp
  omega

end Path
end Barrier.Assemble

