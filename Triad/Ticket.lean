import Triad.DistinctRuns

/-! A name for a section, only in terms of the fixed local inputs to
its physical increment. An arbitrary deterministic assignment of these
names to sections suffices for the equality argument. In particular this
permits identifying all names that give exactly the same increment. -/
namespace Barrier.Marker
noncomputable section
open Timeline Timeline.Job Ledger
set_option synthInstance.maxSize 1024

structure Ticket where
  time : ℕ
  op : ℕ
  level : ℕ
  child : ℕ
  old : Stream
  new : Stream
  fromSig : Signature
  toSig : Signature
  copies : Write
  paid : File

def firstSig (p : Job) (K : Arity) (L : Lights) : Signature :=
  ⟨p.fromCount,oldR p,reads p.source K L⟩

def lastSig (p : Job) (K : Arity) (L : Lights) : Signature :=
  ⟨p.toCount,newR p,reads p.target K L⟩

def proposed (t : ℕ) (u : Job) (old new : Stream) (l k : Trit) (d : Demand) : Ticket :=
  ⟨t%64,u.op,u.d,u.a,old,new,⟨u.fromCount,oldR u,l⟩,⟨u.toCount,newR u,k⟩,
    d.page,deposit (t+62) d.page.retire d.amount⟩

def wanted (t : ℕ) (p : Job) (K : Arity) (B : Latent) (L : Lights) (d : Demand) : Ticket :=
  ⟨t%64,p.op,p.d,p.a,B (p.fromKind,p.fromLevel),B (p.toKind,p.toLevel),
    firstSig p K L,lastSig p K L,d.page,deposit (t+62) d.page.retire d.amount⟩

theorem payment_time {t v : ℕ} (e : t%64=v%64) (d : Demand) :
    deposit (t+62) d.page.retire d.amount = deposit (v+62) d.page.retire d.amount := by
  cases h : d.page.retire with
  | none => rfl
  | some i =>
    have a : Ledger.index (t+62) i=Ledger.index (v+62) i :=
      Prod.ext (show (t+62)%64=(v+62)%64 by omega) rfl
    unfold deposit
    simp only [a]

theorem reads_eq (s : Place) (K : Arity) {L R : Lights}
    (e : ∀ u : Lamp, u.height=s.level → L u=R u) : reads s K L = reads s K R := by
  unfold reads
  rw [e (tracked s s.level) rfl]

theorem wanted_low (t : ℕ) (p : Job) (K : Arity) (B : Latent) (d : Demand) {L R : Lights}
    (e : ∀ u : Lamp, u.height≤p.d → L u=R u) :
    wanted t p K B L d = wanted t p K B R d := by
  have l : p.source.level≤p.d := by change p.fromLevel ≤ _; unfold fromLevel; split <;> omega
  have r : p.target.level≤p.d := by change p.toLevel ≤ _; unfold toLevel; split <;> omega
  unfold wanted firstSig lastSig
  rw [reads_eq p.source K (fun u t => e u (t ▸ l)),reads_eq p.target K (fun u t => e u (t ▸ r))]

variable {enc : Phase → Stream → Signature → Stream} {x y : Tag Signature} {p r u : Job}
  {old new : Stream} {l k : Trit} {t : ℕ} {K : Arity} {H : ℕ}

theorem Mark.ticket (m : Mark enc x y p r u old new l k t)
    (a : Legal K H p) (b : Legal K H u) (same : p.bare=r.bare)
    (T : ℕ) (clock : x.face.time%64=T%64) {L R : Lights}
    (input : x.value=firstSig r K L) (output : y.value=lastSig p K R)
    (high : ∀ i : Lamp, i.height ≤ p.d → L i=R i)
    {d e : Demand} (eq : Kit.EquivalentPayment T d e) :
    proposed t u old new l k d = wanted T r K x.hidden L e := by
  obtain ⟨op,lv,child,_⟩ := m.role a b
  obtain ⟨o,fs,n,ls⟩ := m.motion.uncopy m.inject
  have tick : x.face.time%64=t%64 := congrArg Prod.fst m.motion.headers.1
  have clk := tick.symm.trans clock
  have xeq : x.face.phase=(r.fromKind,r.fromLevel) := by rw [m.first]; rfl
  have yeq : y.face.phase=(p.toKind,p.toLevel) := by rw [m.last]; rfl
  rw [xeq] at o
  rw [yeq,← m.motion.latent m.inject] at n
  have rr : r.op=p.op := by have := congrArg Job.op same.symm; exact this
  have rd : r.d=p.d := by have := congrArg Job.d same.symm; exact this
  have rc : r.a=p.a := by have := congrArg Job.a same.symm; exact this
  have rk : (r.toKind,r.toLevel)=(p.toKind,p.toLevel) := by
    have := congrArg (fun j : Job => (j.toKind,j.toLevel)) same.symm
    exact this
  have rm : lastSig r K L=lastSig p K L := by
    have := congrArg (fun j : Job => lastSig j K L) same.symm
    exact this
  have rh : lastSig p K L=lastSig p K R := by
    have hi : p.target.level ≤ p.d := by change p.toLevel ≤ _; unfold toLevel; split <;> omega
    unfold lastSig
    rw [reads_eq p.target K (fun i t => high i (t ▸ hi))]
  unfold proposed wanted
  rw [clk,rr,rd,rc,op,lv,child,o,rk,n,← fs,← ls,input,output,rm,rh,payment_time clk,eq.2,eq.1]

end
end Barrier.Marker

