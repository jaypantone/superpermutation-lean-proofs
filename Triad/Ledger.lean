import Triad.Slots
import Triad.Device

/-! A physical file still has two old values in it. Its virtual file
is obtained by overlaying the two outstanding records. The surviving
old value of the immediately preceding job authenticates its forecast. -/
namespace Barrier.Ledger
noncomputable section
set_option synthInstance.maxSize 1024

def index (t : ℕ) (n : Note) : Entry := (t%64,n.level)

def overlay (t : ℕ) (r : Record) (R : File) : File :=
  match r with
  | none => R
  | some n => Function.update R (index t n) n.value

def deposit (t : ℕ) (r : Record) (m : Message) : File :=
  match r with
  | none => 0
  | some n => fun k => if k=index t n then m else 0

structure Store where
  page : Copies
  R : File

structure Demand where
  page : Write
  amount : Message

def Store.view (x : Store) (t : ℕ) : File :=
  overlay (t+63) x.page.recent (overlay (t+62) x.page.due x.R)

def Store.agrees (x : Store) (t : ℕ) : Prop :=
  ∀ n, x.page.receipt=some n → x.R (index (t+61) n) = n.value

structure Apply (t : ℕ) (x y : Store) (w : Demand) : Prop where
  slots : Added t x.page y.page w.page
  file : y.R = x.R + deposit (t+62) w.page.retire w.amount

variable {t : ℕ} {x y z : Store} {w u : Demand} {r : Record} {n : Note}

theorem overlay_add (R : File) (s : ℕ) (a : Record) (m : Message) :
    overlay s a (R + deposit s a m) = overlay s a R := by
  cases a with
  | none => simp [overlay,deposit]
  | some p =>
    funext k
    by_cases e : k=index s p
    · simp [overlay,e]
    simp [overlay,deposit,e]

theorem overlay_off (R : File) (s : ℕ) (a : Record) {k : Entry} (ne : k.1 ≠ s%64) :
    overlay s a R k = R k := by
  cases a with
  | none => rfl
  | some p =>
    have e : k ≠ index s p := fun h => ne (congrArg Prod.fst h)
    simp [overlay,e]

theorem conserved (s : ℕ) (R : File) (a : Record) (m : Message) {k : Entry}
    (ne : k.1 ≠ s%64) : (R + deposit s a m) k = R k := by
  cases a with
  | none => simp [deposit]
  | some p =>
    have e : k ≠ index s p := fun h => ne (congrArg Prod.fst h)
    simp [deposit,e]

theorem Store.fresh (x : Store) (t j : ℕ) : x.view t (t%64,j) = x.R (t%64,j) := by
  unfold view
  rw [overlay_off _ _ _ (by change t%64 ≠ _; omega),
    overlay_off _ _ _ (by change t%64 ≠ _; omega)]

theorem Apply.untouched (a : Apply t x y w) (p : Note) :
    x.R (index (t+63) p) = y.R (index (t+63) p) := by
  rw [a.file,conserved _ _ _ _ (by simp only [index]; omega)]

theorem Apply.read (a : Apply t x y w) (next : y.agrees (t+1))
    (due : x.page.due=some n) :
    x.R (index (t+62) n) + w.amount = n.value := by
  have p := a.slots.read
  have receipt : y.page.receipt = some n := p.carried.symm.trans (p.retired.trans due)
  have h := next _ receipt
  rw [show t+1+61=t+62 by omega,a.file,p.retired,due] at h
  simpa only [Pi.add_apply,deposit,ite_true] using h

theorem Apply.pay (a : Apply t x y w) (next : y.agrees (t+1))
    (due : x.page.due=some n) {m : Message}
    (forecast : x.R (index (t+62) n) + m = n.value) : w.amount=m :=
  add_left_cancel ((a.read next due).trans forecast.symm)

theorem Apply.retired (a : Apply t x y w) (next : y.agrees (t+1)) :
    y.R = overlay (t+62) x.page.due x.R := by
  cases e : x.page.due with
  | none => simp [a.file,a.slots.read.retired,e,deposit,overlay]
  | some n =>
    have h := a.read next e
    funext k
    rw [a.file,a.slots.read.retired,e]
    by_cases q : k=index (t+62) n
    · simpa [deposit,overlay,q] using h
    simp [deposit,overlay,q]

theorem Apply.file_view (a : Apply t x y w) (next : y.agrees (t+1)) :
    y.view (t+1) = overlay t w.page.fresh (x.view t) := by
  have h : overlay (t+1+63) = overlay t := by
    funext a R
    cases a with
    | none => rfl
    | some p => simp only [overlay,index,show (t+1+63)%64=t%64 by omega]
  unfold Store.view
  rw [h,show t+1+62=t+63 by omega,← a.slots.read.new,← a.slots.read.same,a.retired next]

/-- No need to assume either step is the intended one here. -/
theorem Apply.same_view (a : Apply t x y w) (b : Apply t z y u) :
    x.view t = z.view t := by
  have e (x : Store) (w : Demand) (h : Apply t x y w) :
      x.view t = overlay (t+63) y.page.due (overlay (t+62) y.page.receipt y.R) := by
    have r := h.slots.read
    unfold Store.view
    rw [h.file,r.same,← r.carried,r.retired,overlay_add]
  exact (e x w a).trans (e z u b).symm

theorem Apply.previous (a : Apply t x y w) (b : Apply t z y u)
    (recent : x.page.recent=some n) {p : Note} (recent' : z.page.recent=some p) :
    x.R (index (t+63) n) = z.R (index (t+63) p) ∧ n=p := by
  have eq : n=p := Option.some.inj (recent.symm.trans ((a.slots.shared b.slots).1.trans recent'))
  exact ⟨eq ▸ (a.untouched p).trans (b.untouched p).symm,eq⟩

end
end Barrier.Ledger

