import H3.Quotient
import H3.Pivot
namespace H3
abbrev Triple := Z × Z × Z
def solution (d k : Nat) (t : Triple) : Prop :=
  let (x,y,z) := t
  x ≠ (0,0) ∧ y ≠ (0,0) ∧ z ≠ (0,0) ∧ add x (add y z) = (0,0) ∧
  twoGen d (x,y) (1,0) ∧ full d k x ∧ full d k y ∧ full d k z

theorem lowerOrder {d j k : Nat} {t : Triple} (hj : j ≤ k)
    (ht : solution d k t) : solution d j t := by
  obtain ⟨x,y,z⟩ := t
  obtain ⟨a,b,c,h,r,u,v,w⟩ := ht
  have f {x} (hx : full d k x) : full d j x :=
    fun P p hP n hn => hx P p hP n (Nat.le_trans hn hj)
  exact ⟨a,b,c,h,r,f u,f v,f w⟩

def heightSq (d : Nat) (t : Triple) :=
  max (N d t.1) (max (N d t.2.1) (N d t.2.2))
def hasUnit (d : Nat) (t : Triple) :=
  N d t.1 = 1 ∨ N d t.2.1 = 1 ∨ N d t.2.2 = 1

def Exhaustion (d : Nat) :=
  ∀ t, solution d 5 t → heightSq d t ≤ 2^(2*bits d) → False
def UnitSearch (e : Entry) :=
  ∀ t, solution e.D 5 t → hasUnit e.D t → heightSq e.D t ≤ 2^(2*unitBits e) → False
def Comparison (e : Entry) :=
  ∀ k ≥ 5, ∀ t, solution e.D k t → ∀ b : Nat, 1000*num e k < b*ltwo*den k →
    heightSq e.D t < 2^(2*b)
def Refined (e : Entry) :=
  ∀ t, solution e.D 5 t → hasUnit e.D t → ∀ b : Nat,
    b ≥ 27 → 13*10^8 < b*ltwo → 0 < thinDen →
    10^8*thinNum e < b*ltwo*q*thinDen → heightSq e.D t ≤ 2^(2*b)

theorem classifiedRange (e : Entry) (he : e ∈ entries)
    (search : Exhaustion e.D) (spectral : Comparison e)
    (k : Nat) (hk : k ≥ 6) (t : Triple) (ht : solution e.D k t) : False :=
  search t (lowerOrder (by omega) ht)
    (Int.le_of_lt (spectral k (by omega) t ht (bits e.D) (coverage e he k hk)))

theorem residual (e : Entry) (he : e ∈ entries) (search : Exhaustion e.D)
    (us : UnitSearch e) (spectral : Comparison e) (refinement : Refined e)
    (k : Nat) (hk : k ≥ 5) (t : Triple) (ht : solution e.D k t) :
    k = 5 ∧ 2^(2*bits e.D) < heightSq e.D t ∧
    heightSq e.D t < 2^(2*e.binaryUp 5) ∧ ¬ hasUnit e.D t := by
  have hf : k = 5 := by
    by_cases h : 6 ≤ k
    · exact False.elim (classifiedRange e he search spectral k h t ht)
    omega
  subst k
  have c := row_valid e he
  simp only [row,Bool.and_eq_true,tight,decide_eq_true_eq] at c
  obtain ⟨_,_,a,b,_⟩ := c.1.1.1.1
  have g := Nat.mul_le_mul_right (den 5) (Nat.le_of_lt b)
  rw [Nat.mul_comm ltwo] at g
  have cut : 1000*num e 5 < e.binaryUp 5 * ltwo * den 5 := by
    have hh := Nat.mul_lt_mul_of_pos_left a (show 0 < 1000 by decide)
    rw [← Nat.mul_assoc 1000,Nat.mul_comm 1000 (e.heightUp 5)] at hh
    exact Nat.lt_of_lt_of_le hh g
  refine ⟨rfl,Int.lt_of_not_ge (search t ht),spectral 5 (by decide) t ht _ cut,?_⟩
  intro small
  have h := List.all_eq_true.mp thinCoverage e he
  simp only [decide_eq_true_eq] at h
  exact us t ht small (refinement t ht small (unitBits e) h.1 h.2.1 h.2.2.1 h.2.2.2.1)

theorem inertTest (e : Entry) (he : e ∈ entries) (hd : 31 < e.D) (x : Z) :
    span e.D (2,0) x ↔ N e.D x % 2 = 0 := by
  have eq : span e.D (2,0) x ↔ x.1%2 = 0 ∧ x.2%2 = 0 := by
    constructor
    · rintro ⟨a,rfl⟩
      simp [mul]
    · intro h
      exact ⟨(x.1/2,x.2/2),by apply Prod.ext <;> simp [mul] <;> omega⟩
  rw [eq]
  let c := -(((e.D+e.D%2)/4:Nat):Int)
  have hc : c%2 = 1 := by
    unfold c
    simp [entries] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> first | decide | simp at hd
  unfold N binaryNorm
  rw [oddD e he,Int.natCast_one,Int.one_mul]
  unfold c at hc
  rw [oddD e he] at hc
  rw [Int.sub_emod,Int.add_emod,Int.mul_emod x.1 x.1,Int.mul_emod x.1 x.2,
    Int.mul_emod _ x.2, Int.mul_emod _ x.2,hc]
  have h : x.1%2=0 ∨ x.1%2=1 := by omega
  have f : x.2%2=0 ∨ x.2%2=1 := by omega
  rcases h with h|h <;> rcases f with f|f <;> rw [h,f] <;> decide

theorem inertPrime (e : Entry) (he : e ∈ entries) (hd : 31 < e.D) :
    NonzeroPrime e.D (span e.D (2,0)) where
  proper := by rw [inertTest e he hd]; simp [N,binaryNorm]
  nonzero := ⟨(2,0),(inertTest e he hd _).mpr (by simp [N,binaryNorm]),by simp [N,binaryNorm]⟩
  sub := by
    rintro x y ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨add a (neg b),by apply Prod.ext <;> dsimp only [mul,add,neg] <;> expandInt⟩
  absorb := (spanClosed _ _).times
  prime := by
    intro x y
    simp only [inertTest e he hd,normStep]
    rw [Int.mul_emod]
    intro h
    by_cases hz : N e.D x % 2 = 0
    · exact .inl hz
    rw [show N e.D x % 2 = 1 by omega] at h
    omega

theorem squareMember {d : Nat} {P : Ideal} (hp : NonzeroPrime d P)
    {x : Z} (h : InPower d P 2 x) (F : Z → Prop)
    (sub : ∀ a b, F a → F b → F (add a (neg b)))
    (prod : ∀ a b, P a → P b → F (mul d a b)) : F x := by
  have aux {a : Z} {n} (g : InPower d P n a) : n = 1 → P a := by
    induction g with
    | base => simp
    | term hx _ _ => exact fun _ => hp.absorb hx _
    | sub _ _ ih ih' => exact fun t => hp.sub (ih t) (ih' t)
  generalize he : 2 = n at h
  induction h with
  | base => contradiction
  | term hx hy _ => exact prod _ _ hx (aux hy (by omega))
  | sub _ _ ih ih' => exact sub _ _ (ih he) (ih' he)

theorem noSignedTwo (e : Entry) (he : e ∈ entries) (x : Z)
    (hs : x = (2,0) ∨ x = (-2,0)) : ¬full e.D 2 x := by
  intro h
  by_cases a : 31 < e.D
  · have p := inertPrime e he a
    have div : span e.D (2,0) x := by
      rw [inertTest e he a]
      rcases hs with rfl|rfl <;> simp [N,binaryNorm]
    have r := squareMember p (h _ p div 2 (by decide)) (fun v => v.1%4 = 0)
      (by simp [add,neg]; intros; omega) (by
        rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
        exact Int.emod_eq_zero_of_dvd ⟨(mul e.D u v).1,by
          rw [show (4:Int) = 2*2 by decide]; dsimp only [mul]; expandInt⟩)
    rcases hs with rfl|rfl <;> contradiction
  let r : Int := if e.D = 23 then 2 else 0
  let F (v : Z) := (v.1+r*v.2)%4 = 0
  have div : Q e.D x := by
    rw [qTest e he]
    rcases hs with rfl|rfl <;> simp [primeOf,show e.D ≤ 31 by omega]
  have prod : ∀ u v, Q e.D u → Q e.D v → F (mul e.D u v) := by
    intro u v i j
    rw [qTest e he] at i j
    simp [rootOf,primeOf,show e.D ≤ 31 by omega] at i j
    obtain ⟨b,hb⟩ := Int.dvd_of_emod_eq_zero i
    obtain ⟨c,hc⟩ := Int.dvd_of_emod_eq_zero j
    unfold F r mul
    rw [hb,hc]
    simp [entries] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> simp at a ⊢ <;>
      simp only [Int.two_mul,Int.add_mul,Int.mul_add,Int.mul_assoc] <;> omega
  have p := qIdeal e he
  have f := squareMember p (h _ p div 2 (by decide)) F
    (by unfold F add neg; simp [Int.mul_add,Int.mul_neg]; intros; omega) prod
  unfold F at f
  rcases hs with rfl|rfl <;> simp at f

theorem twoUnits (e : Entry) (he : e ∈ entries) (k : Nat) (hk : 2 ≤ k) (x y z : Z)
    (sx : N e.D x = 1) (sy : N e.D y = 1) :
    ¬ solution e.D k (x,y,z) := by
  intro h
  obtain ⟨_,_,hn,hs,_,_,_,hz⟩ := lowerOrder hk h
  have unitSign (u : Z) (hu : N e.D u = 1) : u = (1,0) ∨ u = (-1,0) := by
    rcases normSmall e he u (by omega) with rfl|f
    · simp [N,binaryNorm] at hu
    exact f
  apply noSignedTwo e he z _ hz
  obtain ⟨a,b⟩ := z
  rcases unitSign x sx with rfl|rfl <;> rcases unitSign y sy with rfl|rfl <;>
    simp [add] at hs hn ⊢ <;> omega
end H3
