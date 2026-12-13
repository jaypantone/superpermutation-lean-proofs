import Triad.StationCount

/-! Uniform insertion has the exact marked-order distribution.
For upper bounds just the injection is enough. -/
namespace Barrier.Lift
noncomputable section
open scoped Classical
open Finset Assemble
variable {α : Type} {β : ℕ→Type} {a D : List α} {o x : α} {g i j m r c : ℕ}
  {F : Fleet α β} {R : Relays β g} {P Q : Point α g} {B : Catalogue β g}
  {k : Fin g} {M N : Mask g} {L : List (Edge α g)} {E : Edge α g}

theorem expand_surj (e : o∈a) (b : F.anchor o=true) (c : (a.filter F.anchor).length=g) :
    Set.SurjOn (@expandPair α g) (↑(station F a o i g ×ˢ range (a.length-1)))
      (↑(orders a o ×ˢ residents F a i)) := by
  rintro ⟨D,x⟩ m
  obtain ⟨p,h⟩ := mem_product.mp m
  obtain ⟨f,k⟩ := members h
  obtain ⟨A,Z,rfl,d⟩ := decode e p b c
  obtain ⟨r,w⟩ := (mem_orders e).mp p
  obtain ⟨j,_,v⟩ := List.mem_flatMap.mp (w.mem_iff.mpr f)
  have nz : x≠A j := fun t => by
    have := F.away i x k
    rw [t,d.1] at this;contradiction
  obtain ⟨u,y,q⟩ := List.append_of_mem ((List.mem_cons.mp v).resolve_left nz)
  let W := Function.update Z j (u++y)
  have s : W j=u++y := Function.update_self _ _ _
  have z : Function.update W j (u++x::y)=Z := by simp [W,←q]
  have a' : (x::word A W).Perm a := by
    apply (put_perm _ _ (offset A W j u.length)).symm.trans
    rw [map_put _ s,z]; exact w
  have t := Point.at_gap s a'
  rw [z] at t
  obtain ⟨l,g,u⟩ := mem_image.mp t
  exact ⟨(⟨A,W,x⟩,l),mem_product.mpr
    ⟨mem_station.mpr ⟨d.remove q,r.all W,a',k⟩,g⟩,Prod.ext u rfl⟩

theorem station_exact (n : a.Nodup) (e : o∈a) (b : F.anchor o=true)
    (c : (a.filter F.anchor).length=g) :
    (station F a o i g).card*(a.length-1)=volume a.length*(residents F a i).card := by
  have h := card_bij (s:=station F a o i g ×ˢ range (a.length-1))
    (t:=orders a o ×ˢ residents F a i) (fun x _ => expandPair x)
    (fun _ m => expand_maps e m) (fun _ m _ k => expand_inj n m k)
    (fun _ v => by obtain ⟨x,m,h⟩ := expand_surj e b c v; exact ⟨x,m,h⟩)
  rwa [card_product,card_product,card_range,orders_card n e] at h

end
end Barrier.Lift

