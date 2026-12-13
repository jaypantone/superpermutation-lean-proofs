import Triad.TailClock
import Triad.TailTime
import Triad.PlainRows

/-! Final jobs are identified by their adjacent phase kinds. The
full counter is a virtual value. Only its current chunk and carry
can be visible in the request. -/
namespace Barrier.Tail
noncomputable section
open Timeline.Job Marker Ledger
set_option synthInstance.maxSize 1024

/-- H is the tree height, K the arity of its root, A the radix of
one counter chunk, k the number of chunks. -/
structure Config where
  H : ℕ
  K : ℕ
  A : ℕ
  k : ℕ
  pos : 0<A

/-- The marker information that can appear on one physical section. -/
structure Label where
  tick : ℕ
  old : Stream
  new : Stream
  pre : Signature
  post : Signature
  change : Write
  amount : File

def stamp (t : ℕ) (old new : Stream) (s r : Signature) (w : Demand) : Label :=
  ⟨t%64,old,new,s,r,w.page,deposit (t+62) w.page.retire w.amount⟩

namespace Config
variable (c : Config)
def phases (i : ℕ) := (kind c.k i,c.H)
def mark (i x : ℕ) (l : Trit) := signature c.k c.A c.K i x l
def signal (L : Lights) := L ⟨c.H,fun _ => 0⟩

def request (t i : ℕ) (R : File) (mu : Digit) (B : Latent) (L : Lights) (x : ℕ) :=
  stamp (t+i) (B (c.phases i)) (B (c.phases (i+1))) (c.mark i x (c.signal L))
    (c.mark (i+1) (forward c.A i x) (c.signal L)) (bill c.H t R mu i)

structure Point (i t x : ℕ) (B : Latent) (L : Lights) (a : Tag Signature) : Prop where
  phase : a.face.phase=c.phases i
  time : a.face.time%64=(t+i)%64
  hidden : a.hidden=B
  stored : a.value=c.mark i x (c.signal L)

structure Proposal (a b : Tag Signature) (j T : ℕ)
    (old new : Stream) (u v : Signature) : Prop where
  valid : j < length c.k
  move : ∃ enc : Phase → Stream → Signature → Stream,
    (∀ p i l r s, enc p i r=enc p l s → i=l ∧ r=s) ∧
    Move enc a b (face c.H c.k j T) (face c.H c.k (j+1) (T+1)) old new u v

variable {c : Config} {a b : Tag Signature} {r i j T x y t s : ℕ}
  {B C : Latent} {L M : Lights} {old new : Stream} {u v : Signature}

theorem Proposal.identify (p : c.Proposal a b j T old new u v)
    (ha : c.Point r t x B L a) (hb : c.Point (i+1) s y C M b)
    (hr : r < length c.k) :
    r=j ∧ i=j ∧ t%64=s%64 ∧ T%64=(t+r)%64 ∧ B=C ∧
    old=B (c.phases r) ∧ new=C (c.phases (i+1)) ∧
    u=c.mark r x (c.signal L) ∧ v=c.mark (i+1) y (c.signal M) := by
  obtain ⟨enc,inj,m⟩ := p.move
  have h : kind c.k r = kind c.k j := congrArg Prod.fst (ha.phase.symm.trans m.phases.1)
  have g : kind c.k (i+1) = kind c.k (j+1) := congrArg Prod.fst (hb.phase.symm.trans m.phases.2)
  have rj := source_inj hr p.valid h
  have ij := target_inj g
  have x1 : a.face.time%64=T%64 := congrArg Prod.fst m.headers.1
  have x2 : b.face.time%64=(T+1)%64 := congrArg Prod.fst m.headers.2
  have q := ha.time
  have z := hb.time
  obtain ⟨f,w,d,k⟩ := m.uncopy inj
  rw [ha.phase,ha.hidden] at f
  rw [hb.phase,hb.hidden] at d
  exact ⟨rj,ij,by omega,by omega,ha.hidden.symm.trans ((m.latent inj).trans hb.hidden),
    f.symm,d.symm,w.symm.trans ha.stored,k.symm.trans hb.stored⟩

theorem stamp_equal {d e : Demand} {s t : ℕ}
    (eq : T%64=t%64) (e' : t%64=s%64)
    (p : Kit.EquivalentPayment t d e) :
    stamp T old new u v d=stamp s old new u v e := by
  unfold stamp
  rw [eq,payment_time eq d,p.2,p.1,payment_time e' e,e']

theorem Proposal.correct (p : c.Proposal a b i T old new u v)
    (ha : c.Point i t x B L a) (hb : c.Point (i+1) s y C L b)
    (counter : y=carryOut c.A i x u) {w : Demand} {R : File} {mu : Digit}
    (paid : Kit.EquivalentPayment (t+i) w (bill c.H s R mu i)) :
    B=C ∧ y=forward c.A i x ∧ stamp T old new u v w=c.request s i R mu C L x := by
  obtain ⟨_,_,tm,eq,h,o,n,f,g⟩ := p.identify ha hb p.valid
  have inc : y=forward c.A i x := by rw [counter,f,mark,realized]
  refine ⟨h,inc,?_⟩
  rw [o,n,h,f,g,inc]
  exact stamp_equal eq (by omega : (t+i)%64=(s+i)%64) paid

theorem Proposal.cannot_tree (p : c.Proposal a b i T old new u v)
    (x : a.face.kind≤2) (y : b.face.kind≤2) : False := by
  obtain ⟨_,_,m⟩ := p.move
  have h : a.face.kind=kind c.k i := congrArg Prod.snd m.headers.1
  have l : b.face.kind=kind c.k (i+1) := congrArg Prod.snd m.headers.2
  have := separates i c.k
  omega

end Config
end
end Barrier.Tail

