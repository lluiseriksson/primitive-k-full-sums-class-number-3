import H3.Cyclic
namespace H3
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def reducedForms (d : Nat) := (List.range (Nat.sqrt (d/3))).flatMap fun i =>
  let a := i+1
  ((List.range (2*a+1)).filterMap fun (j : Nat) =>
    let b := (j:Int)-a
    let n := b.natAbs^2+d
    let c := n/(4*a)
    if n%(4*a) = 0 ∧ a ≤ c ∧ (0 ≤ b ∨ (b.natAbs < a ∧ a < c)) ∧
        Nat.gcd (Nat.gcd a b.natAbs) c = 1 then some (a,b,c) else none)
def fundamental (d : Nat) :=
  let m := if d%4 = 0 then d/4 else d
  decide (0 < d ∧ (d%4 = 3 ∨ (d%4 = 0 ∧ m%4 ≠ 3))) &&
  (List.range 9).all (fun i => m%((i+2)^2) != 0)

theorem firstFive : ((List.range 108).filter fun d =>
    fundamental d && (reducedForms d).length == 3) = entries.map Entry.D := by decide +kernel

def smallRoots (d : Nat) := ([2,3,5] : List Nat).flatMap fun p =>
  ((List.range p).filter fun r => (r*r+p-r+(d+1)/4)%p == 0).map fun (r : Nat) =>
    ((p:Int),(r:Int))

def adjust (p r : Int) := -r+p*(if r = 4 then 1 else 0)
def target (d : Nat) (p r : Int) :=
  if p = primeOf d then -r else -1-adjust p r
def centered (d : Nat) (p r : Int) :=
  target d p r + primeOf d * (if target d p r = 1 then -1 else if target d p r = -2 then 1 else 0)

theorem smallTable : entries.all (fun e => (smallRoots e.D).all fun pr =>
    let (p,r) := pr
    decide (0 < p ∧ 0 < primeOf e.D ∧
      (p = primeOf e.D ∨ N e.D (adjust p r,1) = p*primeOf e.D) ∧
      (centered e.D p r = 0 ∨ centered e.D p r = -1))) = true := by decide +kernel

theorem smallClass (e : Entry) (he : e ∈ entries) (p r : Int)
    (hp : (p,r) ∈ smallRoots e.D) :
    cls e.D (lat e.D p (-r)) = if centered e.D p r = 0 then 1 else 2 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp smallTable e he) _ hp
  simp only [decide_eq_true_eq] at h
  obtain ⟨pos,pq,alt,ht⟩ := h
  have f : Same e.D (lat e.D p (-r)) (lat e.D (primeOf e.D) (centered e.D p r)) := by
    unfold centered
    rw [latShift]
    unfold target
    split
    · subst p
      exact sameRefl _ _
    · have h' := swapLat e he p (adjust p r) _ pos pq (alt.resolve_left (by assumption))
      unfold adjust at *
      rw [latShift] at h'
      exact h'
  have nz : NZ e.D (lat e.D p (-r)) :=
    ⟨_,genL _ _,by simpa [N,binaryNorm] using Int.mul_pos pos pos⟩
  split
  · next eq =>
      rw [eq,← qLat] at f
      exact clsExact e he (genClosed _ _) nz (i:=1) f
  · rw [ht.resolve_left (by assumption),← barQ e he] at f
    exact clsExact e he (genClosed _ _) nz (i:=2) (sameTrans f (sameSymm (squareBar e he)))

def sqLat (d : Nat) := lat d (primeOf d ^ 2) (gamma d).1
theorem sqTest (e : Entry) (he : e ∈ entries) (x : Z) :
    sqLat e.D x ↔ (x.1-(gamma e.D).1*x.2) % (primeOf e.D ^ 2) = 0 := by
  constructor
  · rintro ⟨a,b,rfl⟩
    simp [entries] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;>
      simp [gamma,primeOf,lin,mul,add,Int.mul_add] <;> omega
  · intro h
    refine ⟨((x.1-(gamma e.D).1*x.2)/(primeOf e.D ^ 2),0),(x.2,0),?_⟩
    simp [entries] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> apply Prod.ext <;>
      simp [gamma,primeOf,lin,mul,add] at * <;> omega

theorem qSquare (e : Entry) (he : e ∈ entries) : squareI e.D = sqLat e.D := by
  have sc : Closed e.D (sqLat e.D) := genClosed _ _
  have qc : Closed e.D (squareI e.D) := timesClosed (genClosed _ _)
  funext z
  apply propext
  constructor
  · apply prodInto sc
    intro x y hx hy
    refine mulInto sc x (fixed e.D) ?_ ?_ hy <;> rw [mComm] <;>
      refine mulInto sc _ (fixed e.D) ?_ ?_ hx <;>
      rw [sqTest e he] <;> simp [entries] at he <;>
      rcases he with rfl|rfl|rfl|rfl|rfl <;> decide
  · apply fromGen qc
    · have h : Q e.D (primeOf e.D,0) := genL _ _
      have hh := Times.make (d:=e.D) h h
      simpa [squareI,mul,Int.pow_succ,Int.pow_zero] using hh
    · have h : Times e.D (squareI e.D) (Q e.D) (gamma e.D) := by
        rw [qCube e he]
        exact ⟨_,(mOne _ _).symm⟩
      exact prodInto qc (fun _ _ a _ => qc.times a _) h

theorem cubeCancel (e : Entry) (he : e ∈ entries) (x : Z) :
    let y := mul e.D (mul e.D (gamma e.D) x) (conj e.D (gamma e.D))
    (y.1/(primeOf e.D)^3,y.2/(primeOf e.D)^3) = x := by
  dsimp only
  rw [mComm e.D (gamma e.D) x,mAssoc,mConj]
  simp [entries] at he
  rcases he with rfl|rfl|rfl|rfl|rfl <;> apply Prod.ext <;>
    simp [gamma,N,binaryNorm,mul,primeOf] <;> omega
end H3
