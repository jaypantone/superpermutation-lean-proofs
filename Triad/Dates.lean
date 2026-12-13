import Triad.Positions

/-! A queue records the consecutive differences of the sorted
positions. On reading the queue, the cumulative sums recover the
block of every non-anchor label. -/
namespace Barrier.Lap
noncomputable section
open Hooks Finset
open scoped Classical

variable {b d t : ℕ} {x y : U} {f : Residue} {v w : Blocks b} {q : Queue}

def Dates (x : U) (v : Blocks b) : ℕ → Queue → Prop
  | _,[] => True
  | d,(n,y)::q => (∀ i, label x i=y → (n+d)/4=(v i).val) ∧ Dates x v (d+n) q

theorem Dates.agree (a : Dates x v d q) (h : Dates x w d q)
    (i : Index) (e : label x i∈people q) : v i=w i := by
  induction q generalizing d with
  | nil => contradiction
  | cons z q ih =>
    obtain ⟨n,y⟩ := z
    rcases List.mem_cons.mp e with eq|u
    · exact Fin.ext ((a.1 _ eq).symm.trans (h.1 _ eq))
    exact ih a.2 h.2 u

theorem line (h : v∈sites b) (x : U) (f : Residue) (I : List Index)
    (e : I.Pairwise (fun i j => pos x f v i+5≤pos x f v j))
    (endroom : d+5+28≤4*b) (first : ∀ i∈I, d+5≤pos x f v i) :
    ∃ q : Queue, people q=I.map (label x)++[anchor x] ∧ Ends q (anchor x) ∧ roomy q ∧
      draw q+d+28=4*b ∧ Dates x v d q ∧ Ink 0 (fun i => i≠x) f (origin x f+d) q := by
  induction I generalizing d with
  | nil =>
    let n := 4*b-28-d
    have size : 5≤n := by unfold n;omega
    have gap : n+d+28=4*b := by unfold n;omega
    refine ⟨[(n,anchor x)],rfl,⟨[],n,rfl⟩,?_,?_,⟨?_,trivial⟩,⟨?_,trivial⟩⟩
    · simpa only [roomy,List.mem_singleton,forall_eq] using size
    · simpa [draw] using gap
    · intro i eq
      exact ((label_rest x i).1 eq).elim
    intro _
    exact (shade_dye _).symm.trans (dye_iff.mpr (by unfold origin;omega))
  | cons i I ih =>
    obtain ⟨a,u⟩ := List.pairwise_cons.mp e
    obtain ⟨q,l,⟨v',j,k⟩,r,g,D,p⟩ := ih u (margin x f h i).2 a
    let n := pos x f v i-d
    have start := first _ List.mem_cons_self
    have len : n+d=pos x f v i := by unfold n;omega
    refine ⟨(n,label x i)::q,by simp [l],⟨(n,label x i)::v',j,by rw [k];rfl⟩,
      ?_,?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro z m
      rcases List.mem_cons.mp m with rfl|t
      · change 5≤n;omega
      exact r z t
    · rw [draw_cons]; omega
    · intro j eq
      rw [label_one _ eq,len,index]
    · rwa [Nat.add_comm,len]
    · intro _
      rw [show origin x f+d+n=origin x f+pos x f v i by omega]
      exact color _ _ _ _
    rwa [show origin x f+d+n+0=origin x f+pos x f v i by omega]

def Encodes (x : U) (f : Residue) (v : Blocks b) (c : Checkpoint (4*b) anchor) :=
  c.x=x ∧ Dates x v 0 c.q ∧ Ink 0 (fun i => i≠x) f c.p c.q

theorem make_code (big : 9≤b) (a : f∈palette x) (h : v∈sites b) :
    ∃ c, Encodes x f v c := by
  obtain ⟨I,len,allI,ord⟩ := sorted x f h
  obtain ⟨q,l,e,r,m,z,i⟩ := line (d:=0) h x f I ord (by omega) (fun j _ => (margin x f h j).1)
  have plan : Plan (4*b) x (origin x f) q := by
    refine ⟨?_,r,m,?_,?_,⟨_,(mem_filter.mp (mem_filter.mp a).1).2,i⟩⟩
    · rw [← people_length,l,List.length_append,List.length_map,len]
      rfl
    · rw [l]
      intro eq
      rcases List.mem_append.mp eq with y|y
      · obtain ⟨j,_,u⟩ := List.mem_map.mp y
        exact (label_rest _ j).2 u
      exact different x (List.mem_singleton.mp y)
    intro j
    rw [l]
    by_cases t : j=x
    · exact .inl t
    by_cases k : j=anchor x
    · exact .inr (List.mem_append_right _ (List.mem_singleton.mpr k))
    obtain ⟨d,u⟩ := label_full _ _ k t
    exact .inr (List.mem_append_left _ (List.mem_map.mpr ⟨d,allI d,u⟩))
  exact ⟨⟨x,origin x f,q,start a,e,plan⟩,rfl,z,i⟩

theorem Encodes.unique {g : Residue} {c : Checkpoint (4*b) anchor}
    (a : f∈palette x) (h : g∈palette y)
    (l : Encodes x f v c) (r : Encodes y g w c) : x=y ∧ f=g ∧ v=w := by
  obtain ⟨rfl,D,p⟩ := l
  obtain ⟨rfl,E,q⟩ := r
  have all' (z : U) (ne : z≠c.x) : z∈people c.q := (c.plan.full z).resolve_left ne
  have same (z : U) (ne : z≠c.x) := p.agree q (all' z ne) ne ne
  refine ⟨rfl,?_,funext (fun i => D.agree E i (all' _ (label_rest _ i).2))⟩
  funext z
  by_cases e : z=c.x
  · subst z
    have eq {t : Residue} (y : t∈palette c.x) : t c.x=t (anchor c.x) :=
      (mem_filter.mp (mem_filter.mp (mem_filter.mp y).1).1).2
    rw [eq a,eq h,same _ (different _).symm]
  exact same _ e

end
end Barrier.Lap

