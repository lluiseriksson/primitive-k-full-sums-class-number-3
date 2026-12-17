import H3.Ideals
namespace H3
set_option maxHeartbeats 6000000

def lat (d : Nat) (a t : Int) := twoGen d ((a,0),(t,1))
theorem qLat (d : Nat) : Q d = lat d (primeOf d) 0 := by
  simp [Q,lat,fixed,rootPair,rootOf]
theorem qNZ (d : Nat) : NZ d (Q d) := by
  rw [qLat]
  exact ⟨_,genL _ _,by simp [N,binaryNorm,primeOf]; split <;> decide⟩
theorem oddD (e : Entry) (he : e ∈ entries) : e.D%2 = 1 := by
  simp [entries] at he
  rcases he with rfl|rfl|rfl|rfl|rfl <;> decide
def bar (d : Nat) (I : Ideal) : Ideal := fun x => I (conj d x)
theorem twice (d : Nat) (x : Z) : conj d (conj d x) = x := by
  apply Prod.ext <;> simp [conj,Int.mul_neg] <;> omega
theorem barBar (d : Nat) (I : Ideal) : bar d (bar d I) = I := by
  funext x
  simp [bar,twice]
theorem cMul (d : Nat) (x y : Z) :
    conj d (mul d x y) = mul d (conj d x) (conj d y) := by
  apply Prod.ext <;> dsimp only [conj,mul] <;> expandInt
theorem cAdd (d : Nat) (x y : Z) :
    conj d (add x y) = add (conj d x) (conj d y) := by
  apply Prod.ext <;> dsimp only [conj,add] <;> expandInt
theorem cNorm (d : Nat) (x : Z) : N d (conj d x) = N d x := by
  dsimp only [conj,N,binaryNorm]
  expandInt
theorem barTimes (d : Nat) (I J : Ideal) :
    bar d (Times d I J) = Times d (bar d I) (bar d J) := by
  have f {A B : Ideal} {x} (h : Times d A B x) : Times d (bar d A) (bar d B) (conj d x) := by
    induction h with
    | make a b => rw [cMul]; exact .make (by simpa [bar,twice]) (by simpa [bar,twice])
    | plus _ _ s t => rw [cAdd]; exact .plus s t
  funext x
  apply propext
  change Times d I J (conj d x) ↔ _
  constructor
  · intro h
    simpa [twice] using f h
  · intro h
    have hh := f (A:=bar d I) (B:=bar d J) h
    rw [barBar,barBar] at hh
    exact hh
theorem barSpan (d : Nat) (x : Z) : bar d (span d x) = span d (conj d x) := by
  funext z
  apply propext
  constructor
  · rintro ⟨y,h⟩
    exact ⟨conj d y,by rw [← cMul,← h,twice]⟩
  · rintro ⟨y,rfl⟩
    exact ⟨conj d y,by rw [cMul,twice]⟩
theorem barSame {d : Nat} {I J : Ideal} (h : Same d I J) :
    Same d (bar d I) (bar d J) := by
  obtain ⟨x,y,a,b,h⟩ := h
  refine ⟨conj d x,conj d y,by rwa [cNorm],by rwa [cNorm],?_⟩
  simpa only [barTimes,barSpan] using congrArg (bar d) h
theorem barQ (e : Entry) (he : e ∈ entries) :
    bar e.D (Q e.D) = lat e.D (primeOf e.D) (-1) := by
  funext x
  apply propext
  rw [bar,qTest e he]
  constructor
  · intro h
    refine ⟨((x.1+x.2)/primeOf e.D,0),(x.2,0),?_⟩
    simp [entries] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> apply Prod.ext <;>
      simp [conj,rootOf,primeOf,lin,mul,add] at * <;> omega
  · rintro ⟨a,b,rfl⟩
    simp [entries] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> simp [lin,mul,conj,primeOf,rootOf,add] <;> omega

theorem mulInto {d : Nat} {I : Ideal} (h : Closed d I) (x : Z) (u : Pair)
    (a : I (mul d x u.1)) (b : I (mul d x u.2)) {y} (hy : twoGen d u y) :
    I (mul d x y) := by
  obtain ⟨m,n,rfl⟩ := hy
  rw [lin,mDist,← mAssoc,← mAssoc]
  exact h.plus (h.times a m) (h.times b n)
theorem prodInto {d : Nat} {I J K : Ideal} (h : Closed d K)
    (f : ∀ x y, I x → J y → K (mul d x y)) {z} (hz : Times d I J z) : K z := by
  induction hz with
  | make a b => exact f _ _ a b
  | plus _ _ s t => exact h.plus s t

def divTest (d : Nat) (g x : Z) :=
  let v := mul d (conj d g) x
  decide (x = mul d g (v.1/N d g,v.2/N d g))
theorem divSound {d : Nat} {g x : Z} (h : divTest d g x = true) : span d g x :=
  ⟨_,of_decide_eq_true h⟩

theorem qPair (e : Entry) (he : e ∈ entries) :
    Times e.D (Q e.D) (bar e.D (Q e.D)) = span e.D (primeOf e.D,0) := by
  rw [barQ e he,qLat]
  let q0 := primeOf e.D
  let u : Pair := ((q0,0),(0,1))
  let v : Pair := ((q0,0),(-1,1))
  let I := Times e.D (twoGen e.D u) (twoGen e.D v)
  have hc : Closed e.D I := timesClosed (genClosed _ _)
  funext z
  apply propext
  constructor
  · apply prodInto (spanClosed _ _)
    intro x y hx hy
    refine mulInto (spanClosed _ _) x v ?_ ?_ hy <;> rw [mComm] <;>
      refine mulInto (spanClosed _ _) _ u ?_ ?_ hx <;> apply divSound <;>
      unfold u v q0 <;> simp [entries] at he <;>
      rcases he with rfl|rfl|rfl|rfl|rfl <;> decide
  · rintro ⟨a,rfl⟩
    apply hc.times
    have s : I (mul e.D u.2 v.1) := .make (genR _ _) (genL _ _)
    have t : I (mul e.D u.1 v.2) := .make (genL _ _) (genR _ _)
    have eq : (primeOf e.D,0) =
        add (mul e.D u.2 v.1) (mul e.D (mul e.D u.1 v.2) (-1,0)) := by
      simp [u,v,q0,add,mul]; omega
    rw [eq]
    exact hc.plus s (hc.times t _)

def cubeCoeffs (d : Nat) : Int × Int × Int × Int :=
  match d with
  | 23 => (-1,-1,0,-1)
  | 31 => (1,2,0,1)
  | 59 => (-1,2,-1,1)
  | 83 => (3,2,1,1)
  | _ => (1,3,0,1)

def squareI (d : Nat) := Times d (Q d) (Q d)
theorem qCube (e : Entry) (he : e ∈ entries) :
    Times e.D (squareI e.D) (Q e.D) = span e.D (gamma e.D) := by
  let u := fixed e.D
  let I := Times e.D (squareI e.D) (Q e.D)
  have hc : Closed e.D I := timesClosed (genClosed _ _)
  have sc := spanClosed e.D (gamma e.D)
  funext z
  apply propext
  constructor
  · refine prodInto sc ?_
    intro x y hx hy
    rw [mComm]
    have aux {w} (h : squareI e.D w) : span e.D (gamma e.D) (mul e.D y w) := by
      induction h with
      | plus _ _ s t => rw [mDist]; exact sc.plus s t
      | @make a b ha hb =>
        rw [← mAssoc]
        refine mulInto sc _ u ?_ ?_ hb <;> rw [mComm,← mAssoc] <;>
          refine mulInto sc _ u ?_ ?_ ha <;>
          rw [mComm,← mAssoc] <;> refine mulInto sc _ u ?_ ?_ hy <;>
          apply divSound <;> unfold u <;> simp [entries] at he <;>
          rcases he with rfl|rfl|rfl|rfl|rfl <;> decide
    exact aux hx
  · rintro ⟨a,rfl⟩
    apply hc.times
    let g (x y z : Z) (i : Int) := mul e.D (mul e.D (mul e.D x y) z) (i,0)
    have gen {x y z} (hx : Q e.D x) (hy : Q e.D y) (hz : Q e.D z) (i : Int) :
        I (g x y z i) := hc.times (.make (.make hx hy) hz) _
    have l : Q e.D u.1 := genL _ _
    have r : Q e.D u.2 := genR _ _
    let v := cubeCoeffs e.D
    have eq : gamma e.D = add (add (g u.1 u.1 u.1 v.1) (g u.1 u.1 u.2 v.2.1))
        (add (g u.1 u.2 u.2 v.2.2.1) (g u.2 u.2 u.2 v.2.2.2)) := by
      unfold g u v
      simp [entries] at he
      rcases he with rfl|rfl|rfl|rfl|rfl <;> decide
    rw [eq]
    exact hc.plus (hc.plus (gen l l l _) (gen l l r _)) (hc.plus (gen l r r _) (gen r r r _))

theorem squareBar (e : Entry) (he : e ∈ entries) :
    Same e.D (squareI e.D) (bar e.D (Q e.D)) := by
  refine ⟨(primeOf e.D,0),gamma e.D,by simp [N,binaryNorm,primeOf]; split <;> decide,?_,?_⟩
  · simp [entries] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> decide
  rw [← qPair e he,← qCube e he,tComm e.D _ (squareI e.D),tAssoc]

theorem squareNonPrincipal (e : Entry) (he : e ∈ entries) (g : Z) :
    squareI e.D ≠ span e.D g := by
  intro h
  have qs : Closed e.D (squareI e.D) := timesClosed (genClosed _ _)
  have hs := (principalIff e he qs (timesNZ (qNZ _) (qNZ _))).mpr ⟨_,h⟩
  have hq := barSame (sameTrans (sameSymm (squareBar e he)) hs)
  rw [barBar,oneI,barSpan,show conj e.D (1,0) = (1,0) by simp [conj]] at hq
  obtain ⟨a,ha⟩ := (principalIff e he (genClosed _ _) (qNZ _)).mp hq
  exact nonPrincipal e he a ha
end H3
