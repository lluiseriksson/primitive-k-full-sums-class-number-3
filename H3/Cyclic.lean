import H3.Reduction
import H3.Powers
namespace H3
set_option maxHeartbeats 6000000

def rep (d n : Nat) : Ideal :=
  if n%3 = 0 then oneI d else if n%3 = 1 then Q d else squareI d
theorem repClosed (d n : Nat) : Closed d (rep d n) := by
  unfold rep
  split
  · exact spanClosed _ _
  split
  · exact genClosed _ _
  exact timesClosed (genClosed _ _)
theorem repNZ (d n : Nat) : NZ d (rep d n) := by
  unfold rep
  split
  · exact ⟨(1,0),inOne _ _,by simp [N,binaryNorm]⟩
  split
  · exact qNZ _
  exact timesNZ (qNZ _) (qNZ _)
theorem repEq {i j : Nat} (d : Nat) (h : i%3 = j%3) : rep d i = rep d j := by
  simp only [rep,h]
theorem repStep (e : Entry) (he : e ∈ entries) (i : Nat) :
    Same e.D (Times e.D (rep e.D i) (Q e.D)) (rep e.D (i+1)) := by
  have cases : i%3 = 0 ∨ i%3 = 1 ∨ i%3 = 2 := by omega
  rcases cases with a|a|a
  · rw [repEq (j:=0) _ a,repEq (i:=i+1) (j:=1) _ (by omega)]
    change Same _ (Times _ (oneI _) _) (Q _)
    rw [tOne (show Closed e.D (Q e.D) from genClosed _ _)]
    exact sameRefl _ _
  · rw [repEq (j:=1) _ a,repEq (i:=i+1) (j:=2) _ (by omega)]
    exact sameRefl _ _
  · rw [repEq (j:=2) _ a,repEq (i:=i+1) (j:=0) _ (by omega)]
    exact (principalIff e he (timesClosed (genClosed _ _))
      (timesNZ (repNZ _ 2) (qNZ _))).mpr ⟨_,qCube e he⟩

theorem repAdd (e : Entry) (he : e ∈ entries) (i j : Nat) :
    Same e.D (Times e.D (rep e.D i) (rep e.D j)) (rep e.D (i+j)) := by
  have cases : j%3 = 0 ∨ j%3 = 1 ∨ j%3 = 2 := by omega
  rcases cases with a|a|a
  · rw [repEq (j:=0) _ a,repEq (i:=i+j) (j:=i) _ (by omega),tComm]
    change Same _ (Times _ (oneI _) _) _
    rw [tOne (repClosed _ _)]
    exact sameRefl _ _
  · rw [repEq (j:=1) _ a,repEq (i:=i+j) (j:=i+1) _ (by omega)]
    exact repStep e he i
  · rw [repEq (j:=2) _ a,repEq (i:=i+j) (j:=i+2) _ (by omega)]
    change Same _ (Times _ _ (Times _ (Q _) (Q _))) _
    rw [← tAssoc]
    exact sameTrans (sameTimes (repStep e he i) _) (repStep e he (i+1))

theorem repKernel (e : Entry) (he : e ∈ entries) {i : Nat}
    (h : Same e.D (rep e.D i) (oneI e.D)) : i%3 = 0 := by
  obtain ⟨g,hg⟩ := (principalIff e he (repClosed _ _) (repNZ _ _)).mp h
  by_cases a : i%3 = 0
  · exact a
  unfold rep at hg
  rw [ite_eq_right a] at hg
  split at hg
  · exact False.elim (nonPrincipal e he g hg)
  exact False.elim (squareNonPrincipal e he g hg)

theorem repUnique (e : Entry) (he : e ∈ entries) {i j : Nat}
    (h : Same e.D (rep e.D i) (rep e.D j)) : i%3 = j%3 := by
  let k := 3-j%3
  have f := sameTrans (sameSymm (repAdd e he i k))
    (sameTrans (sameTimes h _) (repAdd e he j k))
  rw [repEq (i:=j+k) (j:=0) _ (by unfold k; omega)] at f
  have := repKernel e he (i:=i+k) f
  unfold k at this
  omega

noncomputable def cls (d : Nat) (I : Ideal) : Nat := by
  classical
  exact if Same d I (oneI d) then 0 else if Same d I (Q d) then 1 else 2
theorem clsBound (d : Nat) (I : Ideal) : cls d I < 3 := by
  unfold cls
  split <;> try split
  all_goals decide

theorem clsRep (e : Entry) (he : e ∈ entries) {I : Ideal} (hi : Closed e.D I)
    (hn : NZ e.D I) : Same e.D I (rep e.D (cls e.D I)) := by
  unfold cls
  split
  · assumption
  split
  · assumption
  have s := reduction e he hi hn
  exact sameTrans ((s.resolve_left (by assumption)).resolve_left (by assumption))
    (sameSymm (squareBar e he))

theorem classNumberThree (e : Entry) (he : e ∈ entries) :
    (∀ I, Closed e.D I → NZ e.D I → ∃ i : Fin 3, Same e.D I (rep e.D i.val)) ∧
    (∀ i j : Fin 3, Same e.D (rep e.D i.val) (rep e.D j.val) ↔ i = j) ∧
    (∀ i j, Same e.D (Times e.D (rep e.D i) (rep e.D j)) (rep e.D ((i+j)%3))) := by
  refine ⟨fun I h n => ⟨⟨_,clsBound _ I⟩,clsRep e he h n⟩,?_,?_⟩
  · intro i j
    constructor
    · intro h
      have := repUnique e he h
      exact Fin.ext (by omega)
    · rintro rfl
      exact sameRefl _ _
  · intro i j
    rw [repEq (i:=(i+j)%3) (j:=i+j) _ (by omega)]
    exact repAdd e he i j

theorem clsExact (e : Entry) (he : e ∈ entries) {I : Ideal} (hi : Closed e.D I)
    (hn : NZ e.D I) {i : Nat} (s : Same e.D I (rep e.D i)) : cls e.D I = i%3 := by
  have h := repUnique e he (sameTrans (sameSymm (clsRep e he hi hn)) s)
  have := clsBound e.D I
  omega

theorem clsBar (e : Entry) (he : e ∈ entries) {I : Ideal} (hi : Closed e.D I)
    (hn : NZ e.D I) : (cls e.D I + cls e.D (bar e.D I))%3 = 0 := by
  have hc : Closed e.D (bar e.D I) := by
    constructor
    · intro x y a b
      rw [bar,cAdd]
      exact hi.plus a b
    · intro x a y
      rw [bar,cMul]
      exact hi.times a _
  have nz : NZ e.D (bar e.D I) := by
    obtain ⟨x,hx,p⟩ := hn
    exact ⟨conj e.D x,by simpa [bar,twice],by rwa [cNorm]⟩
  have s := barSame (clsRep e he hi hn)
  have h := clsBound e.D I
  have c : cls e.D I = 0 ∨ cls e.D I = 1 ∨ cls e.D I = 2 := by omega
  rcases c with a|a|a <;> rw [a] at s ⊢
  · change Same _ _ (bar _ (span _ (1,0))) at s
    rw [barSpan,show conj e.D (1,0) = (1,0) by simp [conj]] at s
    rw [clsExact e he hc nz (i:=0) s]
  · rw [clsExact e he hc nz (i:=2) (sameTrans s (sameSymm (squareBar e he)))]
  · have f := barSame (squareBar e he)
    rw [barBar] at f
    rw [clsExact e he hc nz (i:=1) (sameTrans s f)]

def idealPow (d : Nat) (I : Ideal) : Nat → Ideal
  | 0 => oneI d
  | n+1 => Times d I (idealPow d I n)
abbrev Word := List (Ideal × Nat)
def idealProduct (d : Nat) : Word → Ideal
  | [] => oneI d
  | (I,n)::w => Times d (idealPow d I n) (idealProduct d w)
noncomputable def weight (d : Nat) : Word → Nat
  | [] => 0
  | (I,n)::w => cls d I * n + weight d w

def Describes (d : Nat) (I : Ideal) (n : Nat) :=
  Closed d I ∧ NZ d I ∧ Same d I (rep d n)
theorem descOne (d : Nat) : Describes d (oneI d) 0 :=
  ⟨repClosed d 0,repNZ d 0,sameRefl d _⟩
theorem descTimes (e : Entry) (he : e ∈ entries) {I J : Ideal} {i j : Nat}
    (x : Describes e.D I i) (y : Describes e.D J j) :
    Describes e.D (Times e.D I J) (i+j) := by
  refine ⟨timesClosed y.1,timesNZ x.2.1 y.2.1,sameTrans (sameTimes x.2.2 J) ?_⟩
  rw [tComm]
  exact sameTrans (sameTimes y.2.2 _) (by rw [tComm]; exact repAdd e he i j)

theorem descPower (e : Entry) (he : e ∈ entries) {I : Ideal} (h : NonzeroPrime e.D I) (n : Nat) :
    Describes e.D (idealPow e.D I n) (cls e.D I*n) := by
  have hc : Closed e.D I := by
    refine ⟨?_,h.absorb⟩
    intro x y a b
    have g := h.sub a (h.absorb b (-1,0))
    simpa [neg,mul] using g
  induction n with
  | zero => rw [Nat.mul_zero]; exact descOne _
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (cls e.D I*n)]
    exact descTimes e he ⟨hc,h.nonzero,clsRep e he hc h.nonzero⟩ ih

theorem principalCriterion (e : Entry) (he : e ∈ entries) (w : Word)
    (hw : ∀ v ∈ w, NonzeroPrime e.D v.1) :
    (∃ g, idealProduct e.D w = span e.D g) ↔ weight e.D w % 3 = 0 := by
  have hh : Describes e.D (idealProduct e.D w) (weight e.D w) := by
    induction w with
    | nil => exact descOne _
    | cons v w ih =>
      obtain ⟨I,n⟩ := v
      exact descTimes e he (descPower e he (hw (I,n) (by simp)) n)
        (ih fun a ha => hw a (by simp [ha]))
  rw [← principalIff e he hh.1 hh.2.1]
  constructor
  · exact fun h => repKernel e he (sameTrans (sameSymm hh.2.2) h)
  · intro h
    have := hh.2.2
    rw [repEq (j:=0) _ h] at this
    exact this

theorem fullCriterion (e : Entry) (he : e ∈ entries) (k : Nat) (w : Word)
    (hw : ∀ v ∈ w, NonzeroPrime e.D v.1 ∧ k ≤ v.2) :
    (∃ g, idealProduct e.D w = span e.D g) ↔ weight e.D w % 3 = 0 :=
  principalCriterion e he w (fun v hv => (hw v hv).1)
end H3
