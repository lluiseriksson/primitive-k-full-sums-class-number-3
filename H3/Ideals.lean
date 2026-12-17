import H3.Classes
namespace H3
set_option maxHeartbeats 5000000

variable {d : Nat} {I J K : Ideal}
theorem mComm (d : Nat) (x y : Z) : mul d x y = mul d y x := by
  apply Prod.ext <;> simp only [mul,Int.mul_comm,Int.mul_left_comm] <;> omega
theorem mAssoc (d : Nat) (x y z : Z) :
    mul d (mul d x y) z = mul d x (mul d y z) := by
  apply Prod.ext <;> dsimp only [mul] <;> expandInt
theorem mDist (d : Nat) (x y z : Z) :
    mul d x (add y z) = add (mul d x y) (mul d x z) := by
  apply Prod.ext <;> dsimp only [mul,add] <;> expandInt
theorem mOne (d : Nat) (x : Z) : mul d x (1,0) = x := by simp [mul]
theorem mConj (d : Nat) (x : Z) : mul d x (conj d x) = (N d x,0) := by
  apply Prod.ext <;> dsimp only [mul,conj,N,binaryNorm] <;> expandInt
theorem mCancel {x y z : Z} (hx : 0 < N d x) (h : mul d x y = mul d x z) : y = z := by
  have hh := congrArg (mul d (conj d x)) h
  rw [← mAssoc,← mAssoc,mComm d (conj d x),mConj] at hh
  simp [mul] at hh
  exact Prod.ext (Int.eq_of_mul_eq_mul_left (by omega) hh.1)
    (Int.eq_of_mul_eq_mul_left (by omega) hh.2)

structure Closed (d : Nat) (I : Ideal) : Prop where
  plus : ∀ {x y}, I x → I y → I (add x y)
  times : ∀ {x}, I x → ∀ y, I (mul d x y)
def NZ (d : Nat) (I : Ideal) := ∃ x, I x ∧ 0 < N d x
def oneI (d : Nat) := span d (1,0)
theorem inOne (d : Nat) (x : Z) : oneI d x := ⟨x,by simp [mul]⟩
theorem spanClosed (d : Nat) (x : Z) : Closed d (span d x) where
  plus := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨_,(mDist d x a b).symm⟩
  times := by rintro _ ⟨a,rfl⟩ b; exact ⟨_,mAssoc d x a b⟩
theorem genClosed (d : Nat) (u : Pair) : Closed d (twoGen d u) where
  plus := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,f,rfl⟩
    exact ⟨add a c,add b f,by apply Prod.ext <;> dsimp only [add,lin,mul] <;> expandInt⟩
  times := by rintro _ ⟨a,b,rfl⟩ y; exact ⟨_,_,linClosed d u a b y⟩
theorem genL (d : Nat) (u : Pair) : twoGen d u u.1 :=
  ⟨(1,0),(0,0),by simp [lin,mul,add]⟩
theorem genR (d : Nat) (u : Pair) : twoGen d u u.2 :=
  ⟨(0,0),(1,0),by simp [lin,mul,add]⟩
theorem fromGen (h : Closed d I) {u : Pair} (hl : I u.1) (hr : I u.2)
    {z} (hz : twoGen d u z) : I z := by
  obtain ⟨a,b,rfl⟩ := hz
  exact h.plus (h.times hl a) (h.times hr b)

inductive Times (d : Nat) (I J : Ideal) : Z → Prop where
  | make {x y} : I x → J y → Times d I J (mul d x y)
  | plus {x y} : Times d I J x → Times d I J y → Times d I J (add x y)

theorem timesClosed (h : Closed d J) : Closed d (Times d I J) where
  plus := Times.plus
  times := by
    intro x hx z
    induction hx with
    | make a b => rw [mAssoc]; exact .make a (h.times b z)
    | plus _ _ s t =>
      rw [mComm,mDist,mComm d z,mComm d z]
      exact .plus s t

theorem timesNZ (h : NZ d I) (k : NZ d J) : NZ d (Times d I J) := by
  obtain ⟨x,hx,p⟩ := h
  obtain ⟨y,hy,r⟩ := k
  exact ⟨_,.make hx hy,by rw [normStep]; exact Int.mul_pos p r⟩

theorem tComm (d : Nat) (I J : Ideal) : Times d I J = Times d J I := by
  have f {A B : Ideal} {x} (h : Times d A B x) : Times d B A x := by
    induction h with
    | make a b => rw [mComm]; exact .make b a
    | plus _ _ a b => exact .plus a b
  exact funext fun _ => propext ⟨f,f⟩

theorem tAssoc (d : Nat) (I J K : Ideal) :
    Times d (Times d I J) K = Times d I (Times d J K) := by
  apply funext
  intro z
  apply propext
  constructor
  · intro h
    induction h with
    | plus _ _ a b => exact .plus a b
    | @make x y a b =>
      induction a with
      | make i j => rw [mAssoc]; exact .make i (.make j b)
      | plus _ _ s t =>
        rw [mComm,mDist,mComm d y,mComm d y]
        exact .plus s t
  · intro h
    induction h with
    | plus _ _ a b => exact .plus a b
    | make a b =>
      induction b with
      | make i j => rw [← mAssoc]; exact .make (.make a i) j
      | plus _ _ s t => rw [mDist]; exact .plus s t

theorem tSpan (hi : Closed d I) (x z : Z) :
    Times d (span d x) I z ↔ ∃ y, I y ∧ z = mul d x y := by
  constructor
  · intro h
    induction h with
    | @make u v a b =>
      obtain ⟨r,rfl⟩ := a
      exact ⟨_,hi.times b r,by rw [mAssoc,mComm d r]⟩
    | plus _ _ s t =>
      obtain ⟨u,a,rfl⟩ := s
      obtain ⟨v,b,rfl⟩ := t
      exact ⟨_,hi.plus a b,(mDist d x u v).symm⟩
  · rintro ⟨_,hy,rfl⟩
    exact .make ⟨_,(mOne d x).symm⟩ hy

theorem spanTimes (d : Nat) (x y : Z) :
    Times d (span d x) (span d y) = span d (mul d x y) := by
  funext z
  apply propext
  rw [tSpan (spanClosed d y)]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨a,(mAssoc d x y a).symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,⟨a,rfl⟩,mAssoc d x y a⟩

theorem tOne (hi : Closed d I) : Times d (oneI d) I = I := by
  funext z
  apply propext
  rw [oneI,tSpan hi]
  simp [mul]

def Same (d : Nat) (I J : Ideal) := ∃ x y, 0 < N d x ∧ 0 < N d y ∧
  Times d (span d x) I = Times d (span d y) J
theorem sameRefl (d : Nat) (I : Ideal) : Same d I I :=
  ⟨(1,0),(1,0),by simp [N,binaryNorm],by simp [N,binaryNorm],rfl⟩
theorem sameSymm (h : Same d I J) : Same d J I := by
  obtain ⟨x,y,a,b,h⟩ := h
  exact ⟨y,x,b,a,h.symm⟩
theorem sameTrans (s : Same d I J) (t : Same d J K) : Same d I K := by
  obtain ⟨x,y,a,b,h⟩ := s
  obtain ⟨u,v,c,f,g⟩ := t
  refine ⟨mul d u x,mul d y v,by rw [normStep]; exact Int.mul_pos c a,
    by rw [normStep]; exact Int.mul_pos b f,?_⟩
  rw [← spanTimes,← spanTimes,tAssoc,tAssoc,h,← tAssoc,tComm d (span d u),tAssoc,g]

theorem sameTimes (h : Same d I J) (K : Ideal) : Same d (Times d I K) (Times d J K) := by
  obtain ⟨x,y,a,b,h⟩ := h
  exact ⟨x,y,a,b,by rw [← tAssoc,← tAssoc,h]⟩

theorem principalIff (e : Entry) (he : e ∈ entries) {I : Ideal} (hi : Closed e.D I) (hn : NZ e.D I) :
    Same e.D I (oneI e.D) ↔ ∃ g, I = span e.D g := by
  constructor
  · rintro ⟨x,y,hx,_,h⟩
    rw [tComm e.D _ (oneI e.D),tOne (spanClosed e.D y)] at h
    have mem : Times e.D (span e.D x) I y := by rw [h]; exact ⟨_,(mOne e.D y).symm⟩
    obtain ⟨g,hg,rfl⟩ := (tSpan hi _ _).mp mem
    refine ⟨g,funext fun z => propext ⟨fun hz => ?_,?_⟩⟩
    · have h' := (tSpan hi x (mul e.D x z)).mpr ⟨_,hz,rfl⟩
      rw [h] at h'
      obtain ⟨a,ha⟩ := h'
      rw [mAssoc] at ha
      exact ⟨_,mCancel hx ha⟩
    · rintro ⟨a,rfl⟩
      exact hi.times hg a
  · rintro ⟨g,rfl⟩
    obtain ⟨_,⟨a,rfl⟩,p⟩ := hn
    rw [normStep] at p
    have ng : 0 < N e.D g := by
      by_cases h : N e.D g < 4
      · rcases normSmall e he g h with rfl|rfl|rfl <;> simp [N,binaryNorm] at p ⊢
      omega
    exact ⟨(1,0),g,by simp [N,binaryNorm],ng,tComm e.D _ _⟩
end H3
