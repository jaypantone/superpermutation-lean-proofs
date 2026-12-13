import Triad.Ride

/-! The exact potential law telescopes for paths of arbitrary length. -/
namespace Barrier.Lift
noncomputable section
open Passage Assemble
variable {α : Type} {β : ℕ→Type} {g : ℕ} {o : α} {a : List α}
  {F : Fleet α β} {R : Relays β g} {T : Trip α g} {u v w : Port α}
  {L K : List (Trip α g)}

def charge (L : List (Trip α g)) := (L.map Trip.fee).sum
def wraps (L : List (Trip α g)) := (L.map Trip.wrap).sum
def spanRows (L : List (Trip α g)) := L.flatMap Trip.rows

inductive Travel : Port α → List (Trip α g) → Port α → Prop
  | nil (u : Port α) : Travel u [] u
  | cons (T : Trip α g) {L : List (Trip α g)} {v : Port α}
      (rest : Travel T.dst L v) : Travel T.src (T::L) v

theorem Travel.join (p : Travel u L v) (q : Travel v K w) : Travel u (L++K) w := by
  induction p with
  | nil => exact q
  | cons T _ ih => exact .cons T (ih q)

theorem Travel.empty (h : Travel (g:=g) u [] v) : u=v := by cases h;rfl

theorem Travel.same (a : Travel u L v) (p : L≠[]) (r : ∀ t∈L, Eligible F R a' o t) :
    u.1.Perm a' ∧ u.2≤a'.length-1 ∧ v.2≤a'.length-1 := by
  induction a with
  | nil => contradiction
  | @cons T L v h ih =>
    have b := (r T List.mem_cons_self).both
    refine ⟨b.1,b.2.2.1,?_⟩
    cases L with
    | nil => rw [←h.empty];exact b.2.2.2
    | cons y z => exact (ih (by simp) (fun _ m => r _ (List.mem_cons_of_mem _ m))).2.2

theorem Travel.account (e : Travel u L v) (r : ∀ t∈L, Eligible F R a o t) :
    Walk u.1 (spanRows L) v.1 ∧ ((spanRows L).map Prod.snd).sum=charge L ∧
      (a.length-1)*L.length+u.2+charge L=
        (spanRows L).length+v.2+(a.length-1)*wraps L := by
  induction e with
  | nil => exact ⟨.stop _,rfl,by simp [spanRows,charge,wraps]⟩
  | @cons T L v h ih =>
    have t := r T List.mem_cons_self
    obtain ⟨p,_,b,k,_⟩ := t.done
    obtain ⟨q,w,d⟩ := ih (fun _ m => r _ (List.mem_cons_of_mem _ m))
    rw [show spanRows (T::L)=T.rows++spanRows L from List.flatMap_cons,
      show charge (T::L)=T.fee+charge L by simp [charge]]
    refine ⟨p.append q,by rw [List.map_append,List.sum_append,b,w],?_⟩
    rw [List.length_append,List.length_cons,Nat.mul_succ,
      show wraps (T::L)=T.wrap+wraps L by simp [wraps],Nat.mul_add]
    rw [Trip.bound t.1,Nat.mul_comm T.wrap] at k
    simp only [Trip.src,Trip.dst] at d ⊢
    omega

theorem Travel.leg (e : Travel u L v) (p : L≠[]) (r : ∀ t∈L, Eligible F R a o t)
    {b : Bool} (h : b=false → u=v) :
    Leg.Legal a ⟨u.1,spanRows L,v.1,b⟩ ∧
      (a.length-1)*L.length≤(spanRows L).length+(a.length-1)*(wraps L+b.toNat) := by
  obtain ⟨t,_,m⟩ := e.same p r
  obtain ⟨s,_,d⟩ := e.account r
  refine ⟨⟨t,s,fun f => congrArg Prod.fst (h f).symm⟩,?_⟩
  rw [Nat.mul_add]
  cases b with
  | true => simp;omega
  | false =>
    obtain rfl := h rfl
    simp;omega

end
end Barrier.Lift

