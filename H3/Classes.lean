import H3.Ring
namespace H3
set_option maxHeartbeats 6000000

abbrev Ideal := Z → Prop
abbrev Pair := Z × Z
def span (d : Nat) (g : Z) : Ideal := fun x => ∃ a, x = mul d g a
def lin (d : Nat) (u : Pair) (a b : Z) := add (mul d u.1 a) (mul d u.2 b)
def twoGen (d : Nat) (u : Pair) : Ideal := fun x => ∃ a b, x = lin d u a b
def rootPair (p r : Int) : Pair := ((p,0),(-r,1))
def fixed (d : Nat) := rootPair (primeOf d) (rootOf d)
def Q (d : Nat) := twoGen d (fixed d)
theorem normForm (e : Entry) (he : e ∈ entries) (a b : Int) :
    4*N e.D (a,b) = (2*a+((e.D%2:Nat):Int)*b)^2 + (e.D:Int)*b^2 := by
  have cert : (e.D:Int) = 2*2*(((e.D+e.D%2)/4:Nat):Int)-
      ((e.D%2:Nat):Int)*((e.D%2:Nat):Int) := by
    simp [entries] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> decide
  rw [cert,show (4:Int)=2*2 by decide]
  dsimp only [N,binaryNorm]
  expandInt

theorem normSmall (e : Entry) (he : e ∈ entries) (x : Z) (h : N e.D x < 4) :
    x = (0,0) ∨ x = (1,0) ∨ x = (-1,0) := by
  obtain ⟨a,b⟩ := x
  have eq := normForm e he a b
  have minD : (15:Int) ≤ e.D := by
    simp [entries] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> decide
  have sq (z : Int) : 0 ≤ z^2 := by
    rw [Int.pow_succ,Int.pow_one]
    by_cases h : 0 ≤ z
    · exact Int.mul_nonneg h h
    simpa [Int.neg_mul,Int.mul_neg] using Int.mul_nonneg (show 0 ≤ -z by omega) (show 0 ≤ -z by omega)
  have hsq := sq (2*a+((e.D%2:Nat):Int)*b)
  have bound (z : Int) (hz : 1 ≤ z) : 1 ≤ z^2 := by
    rw [Int.pow_succ,Int.pow_one]
    exact Int.mul_pos hz hz
  have hb : b = 0 := by
    by_cases hz : b = 0
    · exact hz
    have pb : 1 ≤ b^2 := by
      by_cases w : 0 < b
      · exact bound b w
      simpa [Int.pow_succ,Int.pow_zero,Int.mul_neg,Int.neg_mul] using bound (-b) (by omega)
    have := Int.mul_le_mul_of_nonneg_right minD (sq b)
    omega
  subst b
  simp [N,binaryNorm] at h
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    by_cases h1 : a ≥ 2
    · have := Int.mul_le_mul_of_nonneg_right h1 (show 0 ≤ a by omega)
      omega
    by_cases h2 : a ≤ -2
    · have := Int.mul_le_mul_of_nonneg_right h2 (show 0 ≤ -a by omega)
      rw [Int.mul_neg,Int.mul_neg] at this
      omega
    omega
  simp
  omega

theorem qTest (e : Entry) (he : e ∈ entries) (x : Z) :
    Q e.D x ↔ (x.1+rootOf e.D*x.2)%primeOf e.D = 0 := by
  constructor
  · rintro ⟨⟨a,b⟩,⟨c,f⟩,rfl⟩
    simp [entries] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> simp [lin,fixed,rootPair,mul,add,rootOf,primeOf] <;> omega
  · intro h
    refine ⟨((x.1+rootOf e.D*x.2)/primeOf e.D,0),(x.2,0),?_⟩
    simp [entries] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> apply Prod.ext <;>
      simp [lin,fixed,rootPair,mul,add,primeOf,rootOf] at * <;> omega

theorem qPrime (e : Entry) (he : e ∈ entries) (x y : Z) :
    Q e.D (mul e.D x y) → Q e.D x ∨ Q e.D y := by
  simp only [qTest e he]
  let r := rootOf e.D
  have rel : ((-(((e.D+e.D%2)/4:Nat):Int))+r*((e.D%2:Nat):Int)-r*r)%primeOf e.D=0 := by
    unfold r
    simp [entries] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> decide
  have eq : (mul e.D x y).1+r*(mul e.D x y).2 =
      (x.1+r*x.2)*(y.1+r*y.2)+
      ((-(((e.D+e.D%2)/4:Nat):Int))+r*((e.D%2:Nat):Int)-r*r)*x.2*y.2 := by
    dsimp only [mul]
    expandInt
  change (_ + r * _)%primeOf e.D = 0 → _
  rw [eq,Int.add_emod,Int.mul_emod,Int.mul_emod _ y.2,Int.mul_emod _ x.2,rel]
  intro h
  change (x.1+r*x.2)%primeOf e.D = 0 ∨ (y.1+r*y.2)%primeOf e.D = 0
  generalize x.1+r*x.2 = u at *
  generalize y.1+r*y.2 = v at *
  simp only [Int.zero_mul,Int.zero_emod,Int.add_zero] at h
  by_cases a : ¬e.D ≤ 31
  · simp only [primeOf,a,ite_false] at h ⊢
    have hu : u%3=0 ∨ u%3=1 ∨ u%3=2 := by omega
    rcases hu with hu|hu|hu <;> rw [hu] at h <;> omega
  · simp only [primeOf,show e.D ≤ 31 by omega,ite_true] at h ⊢
    have hu : u%2=0 ∨ u%2=1 := by omega
    rcases hu with hu|hu <;> rw [hu] at h <;> omega

theorem nonPrincipal (e : Entry) (he : e ∈ entries) (g : Z) : Q e.D ≠ span e.D g := by
  intro eq
  have hg : Q e.D g := by
    rw [eq]
    exact ⟨(1,0),by simp [mul]⟩
  have hh : primeOf e.D = 2 ∨ primeOf e.D = 3 := by unfold primeOf; split <;> simp
  have h2 : Q e.D (primeOf e.D,0) := (qTest e he _).mpr (by simp)
  have ht : Q e.D (-rootOf e.D,1) := (qTest e he _).mpr (by simp [show -rootOf e.D + rootOf e.D = 0 by omega])
  rw [eq] at h2 ht
  obtain ⟨u,hu⟩ := h2
  obtain ⟨v,hv⟩ := ht
  have n : 0 < N e.D g * N e.D u ∧ N e.D g * N e.D u ≤ 9 := by
    rw [← normStep,← hu]
    rcases hh with h|h <;> simp [N,binaryNorm,h]
  have gl : 4 ≤ N e.D g := by
    by_cases small : N e.D g < 4
    · rw [qTest e he] at hg
      rcases normSmall e he g small with rfl|rfl|rfl <;> rcases hh with h|h <;> simp [N,binaryNorm,h] at hg n
    omega
  have ul : N e.D u < 4 := by
    by_cases big : N e.D u ≥ 4
    · have := Int.mul_le_mul_of_nonneg_right gl (show 0 ≤ N e.D u by omega)
      omega
    omega
  rcases normSmall e he u ul with rfl|rfl|rfl
  · simp [mul] at hu
    omega
  all_goals
    simp [mul] at hu hv
    obtain ⟨a,b⟩ := hu
    have v1 : g.1 = 2 ∨ g.1 = -2 ∨ g.1 = 3 ∨ g.1 = -3 := by omega
    have v2 : g.2 = 0 := by omega
    rcases v1 with w | w | w | w <;> simp [v2,w] at hv <;> omega

theorem linClosed (d : Nat) (u : Pair) (a b y : Z) :
    mul d (lin d u a b) y = lin d u (mul d a y) (mul d b y) := by
  apply Prod.ext <;> dsimp only [lin,mul,add] <;> expandInt

end H3
