import Triad.Depart

/-! The fields to encode at a cut. A tree cut can be viewed as
the exit from its predecessor or the entrance to its successor. -/
namespace Barrier
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical

structure Badge where
  time : ℕ
  B : Latent
  clock : ℕ
  light : Lights
  place : Place
  sign : Signature
  log : Store

namespace Badge
def face (q : Badge) := faceAt q.time q.place
def form (q : Badge) : Tail.Form := ⟨q.face.phase,q.sign.count⟩
def path (H : ℕ) (q : Badge) := -onPath q.place H q.light
def pre (K : Arity) (p : Job) (time : ℕ) (B : Latent) (x : ℕ) (L : Lights) (r : Store) :
    Badge := ⟨time%64,B,x,L,p.source,firstSig p K L,r⟩
def post (K : Arity) (p : Job) (time : ℕ) (B : Latent) (x : ℕ) (L : Lights) (r : Store) :
    Badge := ⟨time%64,B,x,L,p.target,lastSig p K L,r⟩
def pos (c : Config) (i : ℕ) : Place :=
  ⟨kind c.k i,c.H,if i=0 then c.K else 0,fun _ => 0⟩
def endAt (c : Config) (i time : ℕ) (B : Latent) (x : ℕ) (L : Lights) (r : Store) :
    Badge := ⟨(time+i)%64,B,x,L,pos c i,c.mark i x (c.signal L),r⟩
def root (c : Config) (time : ℕ) (B : Latent) (x : ℕ) (L : Lights) (R : File) :
    Badge := ⟨time%64,B,x,L,⟨0,c.H,0,fun _ => 0⟩,⟨0,0,c.signal L⟩,empty R⟩

variable {c : Config} {K : Arity} {p q : Job} {f : Log} {i n H : ℕ}

theorem sig_join (a : Script K H n f) (l : i+1<n) (L : Lights) :
    lastSig (f i) K L=firstSig (f (i+1)) K L := by
  have next := a.next _ l
  have e := next.joined (a.legal _ (by omega))
  have v : (f i).toCount=(f (i+1)).fromCount := congrArg Place.count e
  have w : newR (f i)=oldR (f (i+1)) := by
    have d := next.rule
    unfold Timeline.Job.Rule at d
    have b := a.memory _ l
    unfold newR oldR
    split_ifs at * <;> omega
  rw [lastSig,firstSig,w,v,e]

theorem transition (a : Script K H n f) (l : i+1<n) (time B x L r) :
    post K (f i) time B x L r=pre K (f (i+1)) time B x L r := by
  rw [post,pre,sig_join a l,(a.next _ l).joined (a.legal _ (by omega))]

theorem first (a : Script K c.H n f) (h : 0<n) (live : 0<K c.H) (time B x L R) :
    pre K (f 0) time B x L (empty R)=root c time B x L R := by
  have path : (f 0).path c.H=fun _ => 0 := by
    funext i
    unfold Job.path
    split
    · next e => exact a.normal _ h _ (.inr e)
    rfl
  have loc : (f 0).source=⟨0,c.H,0,fun _ => 0⟩ := by
    simp [source,fromLevel,fromCount,fromKind,a.root.1,a.root.2,a.child,path]
  have p : firstSig (f 0) K L=⟨0,0,c.signal L⟩ := by
    have t : (f 0).fromCount=0 := congrArg Place.count loc
    rw [firstSig,t,loc,oldR,a.root.2,reads]
    simp only [live,ite_true,ite_eq_right (by decide : ¬(0:ℕ)=3)]
    congr 2
    simp [tracked,placeAt]
  rw [pre,p,loc];rfl

theorem last (u : Final K c.H p) (loc : p.target=⟨0,c.H,K c.H,fun _ => 0⟩)
    (eq : c.K=K c.H) (time B x L r) :
    post K p time B x L r=endAt c 0 time B x L r := by
  have w : p.toCount=K c.H := congrArg Place.count loc
  simp only [post,endAt,loc,lastSig,w,newR,u.step,reads,pos,Config.mark,signature,kind]
  simp [commit,eq,length,show 0≠3+2*c.k by omega]

theorem final (c : Config) (time B x L R) :
    endAt c (length c.k) time B x L (empty R)=root c (time+length c.k) B x L R := by
  have ne : length c.k≠0 := by unfold length;omega
  have q : ¬commit (length c.k) := by unfold length commit;omega
  simp [endAt,root,pos,kind,signature,Config.mark,ne,q]

end Badge
end
end Barrier

