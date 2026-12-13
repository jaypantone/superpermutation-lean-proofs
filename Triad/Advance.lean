import Triad.Ledger

/-! Legality of the forward physical updates, plus the three final
jobs with no new records. -/
namespace Barrier.Ledger
noncomputable section
set_option synthInstance.maxSize 1024

def plan (x : Store) (r : Record) (m : Message) : Demand :=
  ⟨⟨r,x.page.due,x.page.receipt⟩,m⟩

def next (x : Store) (t : ℕ) (r : Record) (m : Message) : Store :=
  ⟨⟨r,x.page.recent,x.page.due⟩,x.R + deposit (t+62) x.page.due m⟩

def Pending (R : File) (s : ℕ) (r : Record) (m : Message) :=
  ∀ n, r=some n → R (index s n) + m = n.value

structure Correct (x : Store) (t : ℕ) (recent due : Message) : Prop where
  receipt : x.agrees t
  latest : Pending x.R (t+63) x.page.recent recent
  older : Pending x.R (t+62) x.page.due due

variable {x y z : Store} {t : ℕ} {a b c m : Message} {r : Record} {w u : Demand}

def empty (R : File) : Store := ⟨⟨none,none,none⟩,R⟩

theorem start (R : File) (t : ℕ) : Correct (empty R) t 0 0 :=
  ⟨fun _ h => by contradiction,fun _ h => by contradiction,fun _ h => by contradiction⟩

theorem move (x : Store) (t : ℕ) (r : Record) (b : Message) :
    Apply t x (next x t r b) (plan x r b) :=
  ⟨Shift.added ⟨rfl,rfl,rfl,rfl,rfl⟩ _,rfl⟩

theorem Correct.step (h : Correct x t a b) (fresh : Pending x.R t r c) :
    Correct (next x t r b) (t+1) c a := by
  constructor
  · intro n e
    change x.page.due = some n at e
    have v := h.older _ e
    change (x.R + deposit (t+62) x.page.due b) (index (t+1+61) n) = _
    rw [e,show t+1+61=t+62 by omega]
    simpa [deposit] using v
  · intro n e
    have v := fresh _ e
    change (x.R + deposit (t+62) x.page.due b) (index (t+1+63) n) + c = _
    rw [conserved _ _ _ _ (by simp only [index]; omega)]
    simpa only [index,show (t+1+63)%64=t%64 by omega] using v
  intro n e
  rw [show t+1+62=t+63 by omega,← (move x t r b).untouched]
  exact h.latest _ e

theorem Correct.apply (h : Correct x t a b) (fresh : Pending x.R t r c) :
    (next x t r b).view (t+1) = overlay t r (x.view t) :=
  (move x t r b).file_view (h.step fresh).receipt

theorem Correct.forced (h : Correct x t a b) (a' : Apply t x y w)
    (post : y.agrees (t+1)) (new : w.page.fresh=r) :
    w.page = (plan x r b).page ∧
    deposit (t+62) w.page.retire w.amount = deposit (t+62) x.page.due b ∧
    y = next x t r b := by
  obtain ⟨p,q,d,e,f⟩ := a'.slots.read
  have del : deposit (t+62) w.page.retire w.amount = deposit (t+62) x.page.due b := by
    rw [d]
    cases he : x.page.due with
    | none => rfl
    | some n => rw [a'.pay post he (h.older _ he)]
  refine ⟨?_,del,?_⟩
  · change w.page = Write.mk r x.page.due x.page.receipt
    rw [← new,← d,← f]
  have file := a'.file
  rw [del] at file
  have eq : y.page = Copies.mk r x.page.recent x.page.due := by rw [← new,p,q,← d,e]
  unfold next
  rw [← file,← eq]

theorem Correct.common (hx : Correct x t a b) (hz : Correct z t c m)
    (p : Apply t x y w) (q : Apply t z y u)
    (recent : x.page.recent ≠ none) : a=c := by
  obtain ⟨n,rev⟩ := Option.ne_none_iff_exists.mp recent
  have ne := rev.symm
  have ze := (p.slots.shared q.slots).1.symm.trans ne
  obtain ⟨same,_⟩ := p.previous q ne ze
  have e := hx.latest _ ne
  rw [same] at e
  exact add_left_cancel (e.trans (hz.latest _ ze).symm)

def flush (x : Store) (t : ℕ) (a b : Message) : Store :=
  next (next (next x t none b) (t+1) none a) (t+2) none 0

theorem Correct.done (h : Correct x t a b) : flush x t a b = empty (x.view t) := by
  have off (R : File) (i : ℕ) : Pending R i none 0 := fun _ e => by contradiction
  have h1 := h.step (off _ _)
  have h2 := h1.step (off _ _)
  have p := h.apply (off _ _)
  have q := h1.apply (off _ _)
  have r := h2.apply (off _ _)
  simp only [overlay] at p q r
  rw [← p,← q,← r]
  rfl

end
end Barrier.Ledger

