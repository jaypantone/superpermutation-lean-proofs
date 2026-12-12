import Arrow.Projection
import Round4.ExceptionalErasure

/-! Reading the three cutoffs from physical prefix masks. The marked site
is numbered 0 and is excluded from the grid code. -/
namespace Arrow
open Round4.Catalogue Finset
variable {n h b d : ℕ}

def profile (p : Prefix n) : Profile :=
  let h := n/3
  match p with
  | none => ⟨0,0,0⟩
  | some (true,t) => ⟨(t.val+3)/3,(t.val+2)/3,(t.val+1)/3⟩
  | some (false,t) =>
    ⟨min h (t.val+1-h), t.val+1-(2*h+1), min h (t.val+1)⟩

theorem legal (eq : n=3*h) (p : Prefix n) : Legal h (profile p) := by
  rcases p with _|⟨_|_,t⟩ <;> simp only [Legal,Fast,Slow,Fit,profile] <;> omega

def place (n s t : ℕ) : Fin (n+1) := ⟨n-(3*t+s),by omega⟩

theorem profile_mask (eq : n=3*h) (p : Prefix n) {s t : ℕ} (hs : s<3) (ht : t<h) :
    ((p.mask (place n s t)).toNat : ℤ) = delta t ((profile p).lane s) := by
  rcases p with _|⟨_|_,i⟩
  · simp [profile,Prefix.mask,delta,Profile.lane]
  all_goals
    have back : n-(n-(3*t+s))=3*t+s := by omega
    have a : (3*t+s)%3=s := by omega
    have c : (3*t+s)/3=t := by omega
    interval_cases s <;> simp [Prefix.mask,thirdRank,place,profile,delta,
      Profile.lane,back,a,c] <;> split_ifs <;> simp_all <;> omega

def pack {n : ℕ} (U : Fin (n+1) → ℤ) : Table := fun s t => U (place n s t)
def laneMiss {n : ℕ} (i : Fin (n+1)) := if i=0 then 3 else (n-i.val)%3
def rowMiss {n : ℕ} (i : Fin (n+1)) := if i=0 then 0 else (n-i.val)/3

theorem row_bound (eq : n=3*h) (large : 4≤h) (i : Fin (n+1)) : rowMiss i<h := by
  have z : (0 : Fin (n+1)).val=0 := rfl
  unfold rowMiss; split <;> omega

theorem away (eq : n=3*h) (i : Fin (n+1)) {s t : ℕ} (hs : s<3) (ht : t<h)
    (ne : s≠laneMiss i ∨ t≠rowMiss i) : place n s t ≠ i := by
  unfold laneMiss rowMiss at ne
  simp only [place,Ne,Fin.ext_iff,Fin.val_zero] at *
  split_ifs at ne <;> omega

theorem whole (eq : n=3*h) (i miss : Fin (n+1)) (nz : i≠0) (ne : i≠miss) :
    ∃ s t : ℕ, s<3 ∧ t<h ∧ (s≠laneMiss miss ∨ t≠rowMiss miss) ∧ place n s t=i := by
  have z : (0 : Fin (n+1)).val=0 := rfl
  refine ⟨(n-i.val)%3,(n-i.val)/3,by omega,by omega,?_,?_⟩
  · unfold laneMiss rowMiss
    split_ifs <;> omega
  · apply Fin.ext
    simp only [place]; omega

end Arrow
