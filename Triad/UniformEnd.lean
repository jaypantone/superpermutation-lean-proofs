import Triad.ViaWalks

/-! Split any alphabet of size n with k the largest multiple of four
at most n-19. A uniform walk theorem on multiples of four suffices. -/
namespace Barrier.Assemble
open Cost SuperpermutationUpperBound

def core (n : ℕ) := n-19-(n-19)%4

theorem core_data {n : ℕ} (p : 22≤n) :
    core n%4=0 ∧ core n+19≤n ∧ n≤core n+22 := by
  unfold core;omega

theorem split {n : ℕ} (p : 45≤n) :
    ∃ (a xs ys : Word n) (s t z : Fin n), n=(ys++(xs++a)).length+3 ∧
      Fresh a s ((t::ys)++xs) ∧ Last (ys++(xs++a)) t s z ∧
      xs.length=16 ∧ ys.length≤3 ∧ a.length=core n := by
  obtain ⟨_,u,v⟩ := core_data (n:=n) (by omega)
  have len : (List.finRange n).length=n := by simp
  have g := List.nodup_finRange n
  generalize List.finRange n=W at len g
  obtain ⟨z,t,s,V,rfl⟩ : ∃ z t s V, W=z::t::s::V := by
    cases W with
    | nil => simp at len;omega
    | cons z W =>
      cases W with
      | nil => simp at len;omega
      | cons t W =>
        cases W with
        | nil => simp at len;omega
        | cons s V => exact ⟨_,_,_,_,rfl⟩
  let l := n-core n-19
  let ys := V.take l
  let xs := (V.drop l).take 16
  let a := (V.drop l).drop 16
  have eq : V=ys++(xs++a) := by simp [ys,xs,a]
  have L : V.length+3=n := by simp at len;omega
  have a' : a.length=core n := by simp only [a,l,List.length_drop];omega
  have x' : xs.length=16 := by simp only [xs,l,List.length_take,List.length_drop];omega
  have y' : ys.length≤3 := by simp only [ys,l,List.length_take];omega
  simp only [List.nodup_cons,List.mem_cons,not_or] at g
  refine ⟨a,xs,ys,s,t,z,by rw [← eq,L],⟨by omega,?_,?_⟩,?_,x',y',a'⟩
  · rw [List.append_assoc,List.cons_append,←eq]
    exact List.nodup_cons.mpr ⟨g.2.1.2,g.2.2.2⟩
  · rw [List.append_assoc,List.cons_append,←eq]
    simp [Ne.symm g.2.1.1,g.2.2.1]
  rw [←eq]
  exact ⟨by omega,g.2.2.2,g.2.1.2,g.2.2.1,g.1.2.2,Ne.symm g.2.1.1,g.1.1,g.1.2.1⟩

def Sufficient (k c : ℕ) :=
  ∀ {n : ℕ} (a : Word n), a.Nodup → a.length=k → ∃ ls y, Report a ls y c

theorem endpoint {c n : ℕ} (p : 45≤n) (r : Sufficient (core n) c) :
    HasSuperpermutationOfLengthAtMost n (envelope n (error c 2)) := by
  obtain ⟨a,xs,ys,s,t,z,q,f,l,v,u,w⟩ := split p
  obtain ⟨h,_,g⟩ := core_data (n:=n) (by omega)
  obtain ⟨_,_,d⟩ := r a f.plain.of_append_right w
  exact via_walks q d (by omega) f l v u (by rw [w,h])

def Upper :=
  ∃ C N : ℕ, ∀ n ≥ N, HasSuperpermutationOfLengthAtMost n (envelope n C)

theorem uniform (h : ∃ c K : ℕ, ∀ k ≥ K, k%4=0 → Sufficient k c) : Upper := by
  obtain ⟨c,K,r⟩ := h
  refine ⟨error c 2,K+45,fun n p => ?_⟩
  obtain ⟨g,_,t⟩ := core_data (n:=n) (by omega)
  exact endpoint (by omega) (r _ (by omega) g)

end Barrier.Assemble

