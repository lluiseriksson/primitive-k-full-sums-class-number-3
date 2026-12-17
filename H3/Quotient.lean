import H3.Small
namespace H3

/-- Nonzero integral ideals in the fixed coordinate ring. -/
structure Integral (d : Nat) where
  carrier : Ideal
  closed : Closed d carrier
  nz : NZ d carrier

def idealEq (d : Nat) : Setoid (Integral d) where
  r x y := Same d x.carrier y.carrier
  iseqv := ⟨fun _ => sameRefl _ _,fun h => sameSymm h,fun h k => sameTrans h k⟩

abbrev Cl (d : Nat) := Quotient (idealEq d)
def clOf {d : Nat} (x : Integral d) : Cl d := Quotient.mk (idealEq d) x

def clMul {d : Nat} (x y : Cl d) : Cl d :=
  Quotient.liftOn₂ x y (fun a b =>
    clOf ⟨Times d a.carrier b.carrier,timesClosed b.closed,timesNZ a.nz b.nz⟩)
    (by
      intro a b c f h k
      apply Quotient.sound
      change Same d (Times d a.carrier b.carrier) (Times d c.carrier f.carrier)
      refine sameTrans (sameTimes h b.carrier) ?_
      rw [tComm,tComm d c.carrier]
      exact sameTimes k _)

def fromResidue (d : Nat) (i : Fin 3) : Cl d :=
  clOf ⟨rep d i.val,repClosed _ _,repNZ _ _⟩

noncomputable def toResidue (e : Entry) (he : e ∈ entries) (x : Cl e.D) : Fin 3 :=
  Quotient.lift (s:=idealEq e.D)
    (fun a => (⟨cls e.D a.carrier,clsBound _ _⟩ : Fin 3))
    (by
      intro a b h
      apply Fin.ext
      have hh := clsExact e he a.closed a.nz (sameTrans h (clsRep e he b.closed b.nz))
      exact hh.trans (Nat.mod_eq_of_lt (clsBound _ _))) x

theorem toFrom (e : Entry) (he : e ∈ entries) (i : Fin 3) :
    toResidue e he (fromResidue e.D i) = i := by
  apply Fin.ext
  exact (clsExact e he (repClosed _ i.val) (repNZ _ i.val)
    (i:=i.val) (sameRefl _ _)).trans (Nat.mod_eq_of_lt i.isLt)

theorem fromTo (e : Entry) (he : e ∈ entries) (x : Cl e.D) :
    fromResidue e.D (toResidue e he x) = x := by
  refine Quotient.inductionOn x ?_
  intro a
  exact Quotient.sound (sameSymm (clsRep e he a.closed a.nz))

theorem classIso (e : Entry) (he : e ∈ entries) :
    (∀ x, fromResidue e.D (toResidue e he x) = x) ∧
    (∀ i, toResidue e he (fromResidue e.D i) = i) ∧
    (∀ x y, toResidue e he (clMul x y) = toResidue e he x + toResidue e he y) := by
  refine ⟨fromTo e he,toFrom e he,?_⟩
  intro x y
  have f (i j : Fin 3) :
      clMul (fromResidue e.D i) (fromResidue e.D j) = fromResidue e.D (i+j) :=
    Quotient.sound ((classNumberThree e he).2.2 i.val j.val)
  rw [← fromTo e he x,← fromTo e he y,f,toFrom,toFrom,toFrom]

theorem singleGenus (e : Entry) (he : e ∈ entries) (x : Cl e.D) :
    ∃ y, clMul y y = x := by
  refine ⟨clMul x x,?_⟩
  have h := (classIso e he).2.2
  have a : toResidue e he (clMul (clMul x x) (clMul x x)) = toResidue e he x := by
    rw [h,h]
    apply Fin.ext
    simp only [Fin.val_add]
    omega
  simpa only [fromTo] using congrArg (fromResidue e.D) a

theorem powerNeg {d : Nat} {P : Ideal} (hp : NonzeroPrime d P)
    {n : Nat} {x} (hx : InPower d P n x) : InPower d P n (neg x) := by
  induction hx with
  | base => exact .base _
  | @term x y n a b _ =>
    have eq : neg (mul d x y) = mul d (mul d x (-1,0)) y := by
      apply Prod.ext <;> dsimp only [mul,neg] <;> expandInt
    rw [eq]
    exact .term (hp.absorb a _) b
  | @sub x y n a b _ _ =>
    have eq : neg (add x (neg y)) = add y (neg x) := by
      apply Prod.ext <;> simp [neg,add] <;> omega
    rw [eq]
    exact .sub b a

theorem powerBridge (e : Entry) (he : e ∈ entries) {P : Ideal} (hp : NonzeroPrime e.D P)
    (n : Nat) (x : Z) : InPower e.D P n x ↔ idealPow e.D P n x := by
  constructor
  · intro hx
    induction hx with
    | base => exact inOne _ _
    | term a _ ih => exact Times.make a ih
    | @sub x y n _ _ i j =>
      have c := (descPower e he hp n).1
      exact c.plus i (by simpa [mul,neg] using c.times j (-1,0))
  · induction n generalizing x with
    | zero => exact fun _ => .base _
    | succ n ih =>
      rw [idealPow]
      intro h
      induction h with
      | make a b => exact .term a (ih _ b)
      | plus _ _ s t =>
        simpa [neg] using InPower.sub s (powerNeg hp t)
end H3
