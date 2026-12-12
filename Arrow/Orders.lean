import Round4.ErasureDegree
import Quantitative.FiniteRoleExecution

/-! The fast batch advances labels three roles at a time around the
odd circle. Its flattened order is the concatenation of three increasing
runs, even though the wave of partial updates is different. -/
namespace Arrow
open Round4.Catalogue
variable {k : ℕ}

structure Sized (k : ℕ) : Prop where
  big : 13≤k
  third : k%3=1

def speed : Bool → ℕ
 | true => 1
 | false => 3

def index (k : ℕ) (b : Bool) (i : ℕ) :=
  if b then i else if i<k/3 then 3*i+2 else if i≤2*(k/3) then 3*(i-k/3)
  else 3*(i-(2*(k/3)+1))+1

def visit (k : ℕ) (b : Bool) (g : ℕ) :=
  if b then g else thirdRank (k-1) g

theorem visit_index (hk : Sized k) (b : Bool) (i : ℕ) (hi : i<k) :
    index k b i<k ∧ visit k b (index k b i)=i := by
  have := hk.third
  cases b
  · simp only [index,visit,thirdRank,Bool.false_eq_true,if_false]
    split_ifs <;> omega
  · exact ⟨hi,rfl⟩

theorem index_visit (hk : Sized k) (b : Bool) (g : ℕ) (hg : g<k) :
    visit k b g<k ∧ index k b (visit k b g)=g := by
  have := hk.third
  cases b
  · simp only [index,visit,thirdRank,Bool.false_eq_true,if_false]
    split_ifs <;> omega
  · exact ⟨hg,rfl⟩

def target (hk : Sized k) (b : Bool) (i : Fin k) : Fin k :=
  ⟨index k b i.val,(visit_index hk b _ i.isLt).1⟩

theorem target_inj (hk : Sized k) (b : Bool) : Function.Injective (target hk b) := by
  intro i j e
  have eq := congrArg (fun g => visit k b (Fin.val g)) e
  simpa only [target,(visit_index hk b _ i.isLt).2,(visit_index hk b _ j.isLt).2,Fin.val_inj] using eq

theorem target_value (hk : Sized k) (b : Bool) (i : Fin k) :
    (((target hk b i).val+1:ℕ):ZMod (k+1))=((i.val+1:ℕ):ZMod (k+1))*speed b := by
  have := hk.third
  cases b
  · change ((index k false i.val+1:ℕ):ZMod (k+1))=((i.val+1:ℕ):ZMod (k+1))*(3:ℕ)
    have wrap : index k false i.val+1=(i.val+1)*3 ∨
        index k false i.val+1+(k+1)=(i.val+1)*3 ∨
        index k false i.val+1+(k+1)*2=(i.val+1)*3 := by
      simp only [index,Bool.false_eq_true,if_false]; split_ifs <;> omega
    rw [← Nat.cast_mul]
    rcases wrap with w|w|w
    · rw [w]
    · rw [← w,Nat.cast_add _ (k+1),ZMod.natCast_self,add_zero]
    · rw [← w,Nat.cast_add _ ((k+1)*2),Nat.cast_mul (k+1) 2,ZMod.natCast_self,zero_mul,add_zero]
  · simp [target,index,speed]

def order (hk : Sized k) (b : Bool) := List.ofFn (target hk b)

@[simp] theorem length_order (hk : Sized k) (b : Bool) : (order hk b).length=k := by simp [order]

theorem normal (hk : Sized k) : order hk true=List.finRange k := by
  rw [order,List.ofFn_eq_map]
  exact List.map_id _

theorem seen (hk : Sized k) (b : Bool) (i : Fin k) (m : ℕ) :
    i ∈ (order hk b).take m ↔ visit k b i.val < m := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j,hj,eq⟩
    have len := hj; rw [List.length_take,length_order] at len
    simp only [order,List.getElem_take,List.getElem_ofFn] at eq
    rw [← eq]
    change visit k b (index k b j)<m
    rw [(visit_index hk b j (by omega)).2]; omega
  · intro yes
    obtain ⟨bound,eq⟩ := index_visit hk b _ i.isLt
    refine ⟨_,show visit k b i.val < _ by rw [List.length_take,length_order]; omega,?_⟩
    simp only [order,List.getElem_take,List.getElem_ofFn]
    exact Fin.ext eq

theorem perm (hk : Sized k) (b : Bool) : (order hk b).Perm (List.finRange k) := by
  have nd : (order hk b).Nodup := by
    rw [order,List.ofFn_eq_map]
    exact (List.nodup_finRange k).map (target_inj hk b)
  apply List.perm_ext_iff_of_nodup nd (List.nodup_finRange k) |>.mpr
  intro i
  have h := (seen hk b i k).mpr (index_visit hk b _ i.isLt).1
  rw [List.take_of_length_le (length_order hk b).le] at h
  exact iff_of_true h (List.mem_finRange _)

end Arrow
