import Arrow.Uniform

variable [Wave.Plan]

namespace Arrow
open CoefficientTwoPrecision FiniteRoles BatchPrefixes Radius
variable {M k : ℕ} [NeZero M]

theorem phase_equal (p : Clock (k+1) M) {x y : ℕ} (hx : x≤M) (hy : y≤M)
    (eq : (x:ZMod M)=y) : (p.phase x:ZMod (k+1))=p.phase y := by
  have period (z : ℕ) (h : z≤M) :
      (p.phase z:ZMod (k+1))=p.phase (z:ZMod M).val := by
    rcases lt_or_eq_of_le h with small|rfl
    · rw [ZMod.val_natCast_of_lt small]
    · rw [ZMod.natCast_self,ZMod.val_zero]; exact p.cyclic
  rw [period _ hx,period y hy,eq]

theorem lane {a : Pace (k+1) M} {u v : Fin ((k+1)/period)}
    {p q : Clock (k+1) M} (left : Follows a u p) (right : Follows a v q)
    {x y : ℕ} (hx : x≤M) (hy : y≤M) (eq : (x:ZMod M)=y)
    (align : (p.phase x:ZMod (k+1))=q.phase y) : u=v := by
  let t := (x:ZMod M).val
  have lt : t<M := ZMod.val_lt _
  have tx : (x:ZMod M)=t := (ZMod.natCast_zmod_val _).symm
  have ty : (y:ZMod M)=t := eq.symm.trans tx
  rw [phase_equal p hx lt.le tx,phase_equal q hy lt.le ty] at align
  obtain ⟨i,hi,lo,up⟩ := a.inside t lt
  obtain ⟨e,le,E⟩ := left t lt i hi lo up
  obtain ⟨f,lf,F⟩ := right t lt i hi lo up
  rw [E,F] at align
  have norm (z c : ℕ) :
      ((period*z+t+2*(i*delays)+c:ℕ):ZMod (k+1))=
      ((period*z+c:ℕ):ZMod (k+1))+(t+2*(i*delays):ℕ) := by
    rw [← Nat.cast_add]; congr 1; omega
  rw [norm,norm] at align
  have bound (z : Fin ((k+1)/period)) (c : ℕ) (h : c≤4*delays) : period*z.val+c<k+1 := by
    have half := Nat.mul_le_mul_left period (show z.val+1≤(k+1)/period from z.isLt)
    have span := half.trans (Nat.mul_div_le (k+1) period)
    rw [Nat.mul_succ] at span
    have p : period=4*delays+1 := rfl
    omega
  have h := congrArg ZMod.val (add_right_cancel align)
  rw [ZMod.val_natCast_of_lt (bound u _ le),ZMod.val_natCast_of_lt (bound v _ lf)] at h
  apply Fin.ext
  have p : period=4*delays+1 := rfl
  have idem (z c : ℕ) (t : c≤4*delays) : (period*z+c)/period=z := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm z]; omega
    · rw [Nat.succ_mul z period,Nat.mul_comm z]; omega
  rw [←idem u e le,←idem v f lf,h]

theorem two_heights (deep : 3≤M) (t s : ℕ) (a b : Bool)
    (hi : (t:ZMod M)+1=(s:ZMod M)+a.toNat)
    (lo : (t:ZMod M)=(s:ZMod M)+b.toNat) : (t:ZMod M)=s := by
  have bad (n : ℕ) (h : 0<n) (small : n<M) (eq : (n:ZMod M)=0) : False :=
    (Nat.not_dvd_of_pos_of_lt h small) ((ZMod.natCast_eq_zero_iff n M).mp eq)
  cases b
  · simpa using lo
  cases a
  · exfalso; apply bad 2 (by decide) (by omega)
    simp only [Bool.toNat_true,Bool.toNat_false,Nat.cast_zero,Nat.cast_one] at hi lo
    norm_num; linear_combination hi-lo
  · simpa using hi

theorem delta_at (deep : 3≤M) (hk : Sized k) (p q : Clock (k+1) M)
    (n m : ℕ) (hn : n<(p.word hk).length) (hm : m<(q.word hk).length) (j : Fin k) :
    let x := prefixPhases (p.batches hk) n
    let y := prefixPhases (q.batches hk) m
    let t := n/k
    let s := m/k
    (∀ i, i≠j → (t:ZMod M)+(x i).toNat=(s:ZMod M)+(y i).toNat) →
    ∃ e : ZMod (k+1), ∀ i, i≠j →
      (q.phase (s+(y i).toNat):ZMod (k+1))-p.phase (t+(x i).toNat)=e := by
  intro x y t s agree
  have kp : 0<k := by have := hk.big; omega
  have tt : t<M := BatchTime.batch_time_lt kp _ (p.orders hk) (p.length_batches hk) n hn
  have ss : s<M := BatchTime.batch_time_lt kp _ (q.orders hk) (q.length_batches hk) m hm
  have xmask (i) : x i=true ↔ visit k (p.slow t) i.val<n%k := by
    rw [show x i=_ from p.mask hk n hn i,decide_eq_true_eq]
  have ymask (i) : y i=true ↔ visit k (q.slow s) i.val<m%k := by
    rw [show y i=_ from q.mask hk m hm i,decide_eq_true_eq]
  by_cases mixed : ∃ i l, i≠j ∧ l≠j ∧ x i=true ∧ x l=false
  · obtain ⟨i,l,ni,nl,xi,xl⟩ := mixed
    have eq := two_heights deep t s (y i) (y l)
      (by simpa [xi] using agree i ni) (by simpa [xl] using agree l nl)
    have same (a) (ne : a≠j) : x a=y a := by
      have h := agree a ne
      rw [eq] at h
      have g := congrArg ZMod.val (add_left_cancel h)
      have size (b : Bool) : b.toNat<M := by cases b <;> simp <;> omega
      rw [ZMod.val_natCast_of_lt (size _),ZMod.val_natCast_of_lt (size _)] at g
      exact (by decide : ∀ b c : Bool, b.toNat=c.toNat → b=c) _ _ g
    have rates := mixed_steps hk (n%k) (m%k) (p.slow t) (q.slow s) j
      (fun a ne => by rw [← xmask,← ymask,same a ne]) i l ni nl
      ((xmask _).mp xi) (by rw [← xmask,xl]; decide)
    refine ⟨(q.phase s:ZMod (k+1))-p.phase t,fun a ne => ?_⟩
    rw [← same a ne]
    cases x a
    · simp
    · simp only [Bool.toNat_true,p.tick t tt,q.tick s ss,Nat.cast_add,rates]
      abel
  · have witness : ∃ i : Fin k, i≠j := by
      have := hk.big
      by_cases h : j.val=0
      · exact ⟨⟨1,by omega⟩,by intro e; have := congrArg Fin.val e; simp at this; omega⟩
      · exact ⟨⟨0,by omega⟩,by intro e; exact h (congrArg Fin.val e.symm)⟩
    obtain ⟨i,ni⟩ := witness
    have same (a) (na : a≠j) : x a=x i := by
      cases ha : x a <;> cases hi : x i
      · rfl
      · exact (mixed ⟨i,a,ni,na,hi,ha⟩).elim
      · exact (mixed ⟨a,i,na,ni,ha,hi⟩).elim
      · rfl
    refine ⟨(q.phase (s+(y i).toNat):ZMod (k+1))-p.phase (t+(x i).toNat),fun a na => ?_⟩
    have h : ((s+(y a).toNat:ℕ):ZMod M)=(s+(y i).toNat:ℕ) := by
      rw [Nat.cast_add,Nat.cast_add,← agree a na,← agree i ni,same a na]
    rw [same a na,phase_equal q (by cases y a <;> simp <;> omega)
      (by cases y i <;> simp <;> omega) h]

end Arrow
