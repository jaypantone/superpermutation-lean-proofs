import Radius.Motion

namespace Radius
open Finset Round4.Catalogue Round4.RendererRanks
variable {M T d J r h : ℕ} [NeZero M]

def signal {J : ℕ} (v : ZMod J) (code : Bool × Fin 11) : ZMod J :=
  (if code.1 then v else -v) + ((code.2.val:ZMod J)-5)

theorem code_of_near {u v : ZMod J} (near : Near 5 u v) : ∃ a, signal v a = u := by
  obtain ⟨e,le,z⟩ := near
  rw [abs_le] at le
  let n : Fin 11 := ⟨(e+5).toNat,by omega⟩
  have eq : (n.val:ZMod J)-5 = (e:ZMod J) := by
    have w : (n.val:ℤ) = e+5 := Int.toNat_of_nonneg (by omega)
    have p := congrArg (fun z : ℤ => (z:ZMod J)) w
    push_cast at p; rw [p,add_sub_cancel_right]
  rcases z with z|z
  · exact ⟨(true,n),by simp [signal,eq,z]⟩
  · exact ⟨(false,n),by simp [signal,eq,z]⟩

theorem same_residue (room : T+1 ≤ M) (q : Shape (d+1) M) (x : ZMod M)
    (apart : Apart T (placed q x)) (j u : Fin (d+2)) (y : Fin (d+2) → Fin M)
    {t t' : ℕ} (ht : t ≤ T) (hu : t' ≤ T) (p p' : Fin (d+2) → Bool)
    (same : pattern T (placed q x) y (amount t p) = pattern T (placed q x) y (amount t' p'))
    (step : p j = p' j)
    (spaced : Spaced (2*(T+1)) (frozenRank q (x+t) j u y p))
    (check : alt J (frozenRank q (x+t) j u y p) = alt J (frozenRank q (x+t') j u y p')) :
    (t:ZMod J) = t' := by
  let a := frozenRank q (x+t) j u y p
  let b := frozenRank q (x+t') j u y p'
  obtain ⟨fixed,move⟩ := frozen_motion room q x apart j u y ht hu p p' same
  have delta : (a u:ℤ)-b u = (t:ℤ)-t' := by simpa [amount,step] using move
  have stable : ord a = ord b := by
    apply ord_stable spaced
    intro i
    change |(a i:ℤ)-b i| ≤ (T:ℤ)+1
    by_cases eq : i=u
    · rw [eq,delta,abs_le]; omega
    · have e : a i = b i := fixed i eq
      rw [e,sub_self,abs_zero]; omega
  have linear := alt_move J u fixed _ delta stable
  rw [check,sub_self,Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at linear
  rcases sign_power (J := J) (ord a u) with e|e
  · rw [e,one_mul] at linear; exact sub_eq_zero.mp linear.symm
  · rw [e,neg_one_mul] at linear; exact sub_eq_zero.mp (neg_eq_zero.mp linear.symm)

theorem time_residues {I : Type} [Fintype I] (J : ℕ) (room : T+1 ≤ M)
    {q : Shape (d+1) M} (raw : RawGeometry r h q) (x : ZMod M)
    (j u : Fin (d+2)) {y : Fin (d+2) → Fin M} (inj : Function.Injective y)
    (hg : 0 < h-1) (ev : Even (d+2)) (div : J ∣ M)
    (wide : 2*(T+1)+2 ≤ 6*(1000000*r)+20)
    (few : (nearPairs T (placed q x) y).card ≤ 10)
    (t : I → ℕ) (ht : ∀ i, t i ≤ T)
    (one : Function.Injective fun i => (t i:ZMod J))
    (base : ZMod J) (tests : ∀ i, ∃ v, RawGeometry r h v ∧ tint J v = base ∧
      SingleTime q (x+t i) j u y v) :
    Fintype.card I ≤ 90112 := by
  classical
  have data (i : I) : ∃ p : Fin (d+2) → Bool, ∃ c : Bool × Fin 11,
      Spaced (2*(T+1)) (frozenRank q (x+t i) j u y p) ∧
      signal base c = alt J (frozenRank q (x+t i) j u y p) := by
    obtain ⟨v,rv,stamp,hit⟩ := tests i
    obtain ⟨p,sp,nr⟩ := spacing J rv hg ev div wide _ _ _ inj hit
    rw [stamp] at nr
    obtain ⟨c,ok⟩ := code_of_near nr
    exact ⟨p,c,sp,ok⟩
  choose p c sp val using data
  let z := placed q x
  let code (i : I) := (pattern T z y (amount (t i) (p i)),p i j,c i)
  have ap := raw_apart raw x (T := T) (by omega)
  have unique : Function.Injective code := by
    intro s l eq
    apply one
    have h1 : c s = c l := congrArg (fun c => c.2.2) eq
    exact same_residue room q x ap j u y (ht s) (ht l) (p s) (p l) (congrArg Prod.fst eq)
      (congrArg (fun c => c.2.1) eq) (sp s) ((val s).symm.trans (h1 ▸ val l))
  have card := Fintype.card_le_of_injective code unique
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at card
  have bound : Fintype.card (Pattern T z y) ≤ 2048 := pattern_card ap few
  simp only [Pattern,Fintype.card_prod] at bound
  omega

theorem same_signal (room : T+1 ≤ M) (q : Shape (d+1) M) (x : ZMod M)
    (apart : Apart T (placed q x)) (j u : Fin (d+2)) (y : Fin (d+2) → Fin M)
    {t t' : ℕ} (ht : t ≤ T) (hu : t' ≤ T) (p p' : Fin (d+2) → Bool)
    (same : pattern T (placed q x) y (amount t p) = pattern T (placed q x) y (amount t' p'))
    (step : p j = p' j)
    (spaced : Spaced (2*(T+1)) (frozenRank q (x+t) j u y p))
    (check : (t:ZMod J) = t') :
    alt J (frozenRank q (x+t) j u y p) = alt J (frozenRank q (x+t') j u y p') := by
  let a := frozenRank q (x+t) j u y p
  let b := frozenRank q (x+t') j u y p'
  obtain ⟨fixed,move⟩ := frozen_motion room q x apart j u y ht hu p p' same
  have delta : (a u:ℤ)-b u = (t:ℤ)-t' := by simpa [amount,step] using move
  have stable : ord a = ord b := by
    apply ord_stable spaced
    intro i
    change |(a i:ℤ)-b i| ≤ (T:ℤ)+1
    by_cases eq : i=u
    · rw [eq,delta,abs_le]; omega
    · have e : a i = b i := fixed i eq
      rw [e,sub_self,abs_zero]; omega
  have linear := alt_move J u fixed _ delta stable
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,check,sub_self,mul_zero] at linear
  exact sub_eq_zero.mp linear

theorem tint_residues {I : Type} [Fintype I] (J : ℕ) (room : T+1 ≤ M)
    {q : Shape (d+1) M} (raw : RawGeometry r h q) (x : ZMod M)
    (j u : Fin (d+2)) {y : Fin (d+2) → Fin M} (inj : Function.Injective y)
    (hg : 0 < h-1) (ev : Even (d+2)) (div : J ∣ M)
    (wide : 2*(T+1)+2 ≤ 6*(1000000*r)+20)
    (few : (nearPairs T (placed q x) y).card ≤ 10)
    (t : I → ℕ) (ht : ∀ i, t i ≤ T)
    (common : ∀ i l, (t i:ZMod J) = t l)
    (base : I → ZMod J) (one : Function.Injective base) (tests : ∀ i, ∃ v, RawGeometry r h v ∧ tint J v = base i ∧
      SingleTime q (x+t i) j u y v) :
    Fintype.card I ≤ 90112 := by
  classical
  have data (i : I) : ∃ p : Fin (d+2) → Bool, ∃ c : Bool × Fin 11,
      Spaced (2*(T+1)) (frozenRank q (x+t i) j u y p) ∧
      signal (base i) c = alt J (frozenRank q (x+t i) j u y p) := by
    obtain ⟨v,rv,stamp,hit⟩ := tests i
    obtain ⟨p,sp,nr⟩ := spacing J rv hg ev div wide _ _ _ inj hit
    rw [stamp] at nr
    obtain ⟨c,ok⟩ := code_of_near nr
    exact ⟨p,c,sp,ok⟩
  choose p c sp val using data
  let z := placed q x
  let code (i : I) := (pattern T z y (amount (t i) (p i)),p i j,c i)
  have ap := raw_apart raw x (T := T) (by omega)
  have unique : Function.Injective code := by
    intro s l eq
    apply one
    have h1 : c s = c l := congrArg (fun c => c.2.2) eq
    have same := same_signal room q x ap j u y (ht s) (ht l) (p s) (p l) (congrArg Prod.fst eq)
      (congrArg (fun c => c.2.1) eq) (sp s) (common s l)
    have equal := (val s).trans (same.trans (val l).symm)
    rw [h1] at equal
    unfold signal at equal
    split at equal <;> simpa using equal
  have card := Fintype.card_le_of_injective code unique
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at card
  have bound : Fintype.card (Pattern T z y) ≤ 2048 := pattern_card ap few
  simp only [Pattern,Fintype.card_prod] at bound
  omega

end Radius
