import H3.Cube
namespace H3
set_option maxHeartbeats 6000000

theorem leastPos (P : Int → Prop) (h : ∃ a, 0 < a ∧ P a) :
    ∃ a, 0 < a ∧ P a ∧ ∀ b, 0 < b → P b → a ≤ b := by
  obtain ⟨x,hx,px⟩ := h
  have aux (n : Nat) (hn : ∃ a, 0 < a ∧ P a ∧ a ≤ n) :
      ∃ a, 0 < a ∧ P a ∧ ∀ b, 0 < b → P b → a ≤ b := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      obtain ⟨a,ha,pa,le⟩ := hn
      by_cases small : ∃ b, 0 < b ∧ P b ∧ b < a
      · obtain ⟨b,hb,pb,lt⟩ := small
        exact ih b.toNat (by omega) ⟨b,hb,pb,by omega⟩
      exact ⟨a,ha,pa,fun b hb pb => Int.le_of_not_gt fun lt => small ⟨b,hb,pb,lt⟩⟩
  exact aux x.toNat ⟨x,hx,px,by omega⟩

theorem leastDiv (P : Int → Prop) {a : Int} (ha : 0 < a) (pa : P a)
    (mn : ∀ b, 0 < b → P b → a ≤ b)
    (sub : ∀ x y k, P x → P y → P (x+y*k)) {b} (hb : P b) : a ∣ b := by
  have eq := Int.emod_add_mul_ediv b a
  have h := sub b a (-(b/a)) hb pa
  rw [Int.mul_neg,show b + -(a*(b/a)) = b%a by omega] at h
  have n := Int.emod_nonneg b (show a ≠ 0 by omega)
  have f := Int.emod_lt_of_pos b ha
  apply Int.dvd_of_emod_eq_zero
  by_cases z : 0 < b%a
  · have := mn _ z h
    omega
  omega

theorem spanGen (d : Nat) (x : Z) (u : Pair) :
    Times d (span d x) (twoGen d u) = twoGen d (mul d x u.1,mul d x u.2) := by
  funext z
  apply propext
  rw [tSpan (genClosed d u)]
  constructor
  · rintro ⟨_,⟨a,b,rfl⟩,rfl⟩
    exact ⟨a,b,by simp only [lin,mDist,mAssoc]⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨_,⟨a,b,rfl⟩,by simp only [lin,mDist,mAssoc]⟩

theorem hermite {d : Nat} {I : Ideal} (hi : Closed d I) (hn : NZ d I) :
    ∃ a t : Int, 0 < a ∧ Same d I (lat d a t) ∧ a ∣ N d (t,1) := by
  obtain ⟨x,hx,pos⟩ := hn
  have n := hi.times hx (conj d x)
  rw [mConj] at n
  obtain ⟨A,hA,pA,minA⟩ := leastPos (fun a => I (a,0)) ⟨_,pos,n⟩
  have vert : I (0,A) := by simpa [mul] using hi.times pA (0,1)
  obtain ⟨B,hB,⟨s,ps⟩,minB⟩ := leastPos (fun b => ∃ a, I (a,b)) ⟨_,hA,0,vert⟩
  have real {a} (h : I (a,0)) : A ∣ a := by
    refine leastDiv _ hA pA minA ?_ h
    intro u v k f g
    simpa [add,mul] using hi.plus f (hi.times g (k,0))
  have imag {a b} (h : I (a,b)) : B ∣ b := by
    refine leastDiv _ hB ⟨s,ps⟩ minB ?_ ⟨a,h⟩
    rintro u v k ⟨i,f⟩ ⟨j,g⟩
    exact ⟨i+j*k,by simpa [add,mul] using hi.plus f (hi.times g (k,0))⟩
  obtain ⟨a,rfl⟩ := imag vert
  have ha := Int.lt_of_mul_lt_mul_left (show B*0 < B*a by simpa) (by omega)
  have bs := imag (hi.times ps (0,1))
  simp at bs
  obtain ⟨t,ht⟩ := bs
  subst s
  have p : I (N d (t,1)*B,0) := by
    have hh := hi.times ps (conj d (t,1))
    have eq : mul d (B*t,B) (conj d (t,1)) = (N d (t,1)*B,0) := by
      apply Prod.ext <;> dsimp only [mul,N,binaryNorm,conj] <;> expandInt
    rwa [eq] at hh
  obtain ⟨w,hw⟩ := real p
  rw [Int.mul_comm _ B,Int.mul_assoc] at hw
  refine ⟨a,t,ha,?_,w,Int.eq_of_mul_eq_mul_left (by omega) hw⟩
  refine ⟨(1,0),(B,0),by simp [N,binaryNorm],by simpa [N,binaryNorm] using Int.mul_pos hB hB,?_⟩
  rw [show span d (1,0) = oneI d from rfl,tOne hi,lat,spanGen]
  simp only [mul,Int.mul_zero,Int.zero_mul,Int.add_zero,Int.mul_one]
  funext z
  apply propext
  constructor
  · obtain ⟨u,v⟩ := z
    intro hz
    obtain ⟨r,rfl⟩ := imag hz
    have rr : I (u-B*t*r,0) := by
      simpa [add,mul,Int.mul_neg,Int.sub_eq_add_neg,show B*r + -(B*r) = 0 by omega] using
        hi.plus hz (hi.times ps (-r,0))
    obtain ⟨l,hl⟩ := real rr
    exact ⟨(l,0),(r,0),by apply Prod.ext <;> simp [lin,mul,add] <;> omega⟩
  · exact fromGen hi pA ps

theorem latShift (d : Nat) (a t k : Int) : lat d a (t+a*k) = lat d a t := by
  have aux (u j : Int) : lat d a u (u+a*j,1) :=
    ⟨(j,0),(1,0),by simp [lin,add,mul,Int.add_comm]⟩
  funext z
  apply propext
  constructor
  · exact fromGen (u:=((a,0),(t+a*k,1))) (genClosed d ((a,0),(t,1))) (genL _ _) (aux t k)
  · have h := aux (t+a*k) (-k)
    rw [Int.mul_neg,show t+a*k+-(a*k) = t by omega] at h
    exact fromGen (u:=((a,0),(t,1))) (genClosed d ((a,0),(t+a*k,1))) (genL _ _) h

theorem swapLat (e : Entry) (he : e ∈ entries) (a t c : Int)
    (ha : 0 < a) (hc : 0 < c) (h : N e.D (t,1) = a*c) :
    Same e.D (lat e.D a t) (lat e.D c (-1-t)) := by
  refine ⟨conj e.D (t,1),(a,0),by rw [cNorm,h]; exact Int.mul_pos ha hc,
    by simpa [N,binaryNorm] using Int.mul_pos ha ha,?_⟩
  rw [lat,lat,spanGen,spanGen]
  dsimp only
  rw [mComm _ (conj _ _) (t,1),mConj,h]
  have eq : mul e.D (conj e.D (t,1)) (a,0) = neg (mul e.D (a,0) (-1-t,1)) := by
    apply Prod.ext <;> dsimp only [conj,mul,neg] <;> rw [oddD e he] <;>
      simp only [Int.natCast_one] <;> expandInt
  rw [eq,show mul e.D (a,0) (c,0) = (a*c,0) by simp [mul]]
  generalize mul e.D (a,0) (-1-t,1) = w
  funext z
  apply propext
  constructor <;> rintro ⟨i,j,rfl⟩
  · exact ⟨j,neg i,by apply Prod.ext <;> dsimp only [lin,neg,mul,add] <;> expandInt⟩
  · exact ⟨neg j,i,by apply Prod.ext <;> dsimp only [lin,neg,mul,add] <;> expandInt⟩

def Reduced (d : Nat) (a b c : Int) := 0 < a ∧ -a < b ∧ b ≤ a ∧ a ≤ c ∧
  (a = c → 0 ≤ b) ∧ 4*a*c-b*b = d

theorem minkowskiTable : entries.all (fun e =>
    decide (4*e.D*10^14*100 < 66^2*31415926^2 ∧ e.D ≤ 107 ∧
      (primeOf e.D = 2 ∨ primeOf e.D = 3) ∧
      0 < N e.D (gamma e.D) ∧ N e.D (gamma e.D) = (primeOf e.D)^3) &&
    (List.range 5).all fun j => (List.range 6).all fun i =>
      let a := (j:Int)+1
      let t := (i:Int)-3
      let b := 2*t+1
      let n := N e.D (t,1)
      decide ((-a < b ∧ b ≤ a ∧ a*a ≤ n ∧ n%a = 0) ↔
        (a = 1 ∧ t = 0 ∨ a = primeOf e.D ∧ (t = 0 ∨ t = -1)))) = true := by decide +kernel

theorem reducedList (e : Entry) (he : e ∈ entries) (a t c : Int)
    (ha : 0 < a) (l : -a < 2*t+1) (r : 2*t+1 ≤ a)
    (ac : a ≤ c) (h : N e.D (t,1) = a*c) :
    Reduced e.D a (2*t+1) c ∧
    ((a = 1 ∧ t = 0) ∨ (a = primeOf e.D ∧ (t = 0 ∨ t = -1))) := by
  have m := List.all_eq_true.mp minkowskiTable e he
  obtain ⟨cert,tab⟩ := Bool.and_eq_true_iff.mp m
  have top := (of_decide_eq_true cert).2.1
  have nf := normForm e he t 1
  rw [h,oddD e he] at nf
  simp only [Int.natCast_one,Int.mul_one,Int.pow_succ,Int.pow_zero,Int.one_mul] at nf
  have bound : a ≤ 5 := by
    have hh := Int.mul_nonneg (show 0 ≤ a-(2*t+1) by omega) (show 0 ≤ a+(2*t+1) by omega)
    have hc := Int.mul_le_mul_of_nonneg_left ac (show 0 ≤ a by omega)
    by_cases small : a ≤ 5
    · exact small
    have big := Int.mul_le_mul_of_nonneg_right (show 6 ≤ a by omega) (show 0 ≤ a by omega)
    rw [Int.mul_add,Int.sub_mul,Int.sub_mul,Int.mul_comm (2*t+1) a] at hh
    omega
  have mem := List.all_eq_true.mp (List.all_eq_true.mp tab (a-1).toNat
    (List.mem_range.mpr (by omega))) (t+3).toNat (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq,show ((a-1).toNat:Int)+1 = a by omega,
    show ((t+3).toNat:Int)-3 = t by omega] at mem
  have res := mem.mp ⟨l,r,by rw [h]; exact Int.mul_le_mul_of_nonneg_left ac (by omega),
    Int.emod_eq_zero_of_dvd ⟨c,h⟩⟩
  refine ⟨⟨ha,l,r,ac,?_,?_⟩,res⟩
  · intro eq
    rcases res with ⟨_,rfl⟩|⟨hp,w|w⟩
    · decide
    · omega
    subst t
    subst c
    have hp' := (of_decide_eq_true cert).2.2.1
    have low : 23 ≤ e.D := by
      simp [entries] at he
      rcases he with rfl|rfl|rfl|rfl|rfl <;> decide
    have eq' : a = 2 ∨ a = 3 := by omega
    have ne : e.D ≠ 35 := by
      simp [entries] at he
      rcases he with rfl|rfl|rfl|rfl|rfl <;> decide
    rcases eq' with rfl|rfl <;> simp at nf <;> omega
  · rw [Int.mul_assoc]
    omega

theorem reduction (e : Entry) (he : e ∈ entries) {I : Ideal} (hi : Closed e.D I)
    (hn : NZ e.D I) :
    Same e.D I (oneI e.D) ∨ Same e.D I (Q e.D) ∨ Same e.D I (bar e.D (Q e.D)) := by
  let P (a : Int) := ∃ t, Same e.D I (lat e.D a t) ∧ a ∣ N e.D (t,1)
  have ex : ∃ a, 0 < a ∧ P a := by
    obtain ⟨a,t,h,s,f⟩ := hermite hi hn
    exact ⟨a,h,t,s,f⟩
  obtain ⟨a,ha,⟨u,s,g⟩,mn⟩ := leastPos P ex
  let k := -((u+a/2)/a)
  let t := u+a*k
  have centered : -a < 2*t+1 ∧ 2*t+1 ≤ a := by
    have m := Int.emod_add_mul_ediv (u+a/2) a
    have f := Int.emod_nonneg (u+a/2) (show a ≠ 0 by omega)
    have r := Int.emod_lt_of_pos (u+a/2) ha
    unfold t k
    rw [Int.mul_neg]
    omega
  have st : Same e.D I (lat e.D a t) := by unfold t; rw [latShift]; exact s
  obtain ⟨w,hw⟩ := g
  let c := w+k*(u+t+1)
  have h : N e.D (t,1) = a*c := by
    have z : N e.D (t,1) = N e.D (u,1)+a*(k*(u+t+1)) := by
      dsimp only [N,binaryNorm,t]
      rw [oddD e he]
      simp only [Int.natCast_one]
      expandInt
    rw [z,hw,← Int.mul_add]
  have hc : 0 < c := by
    have lo : 4 ≤ N e.D (t,1) := by
      by_cases small : N e.D (t,1) < 4
      · rcases normSmall e he _ small with f|f|f <;> simp at f
      omega
    exact Int.lt_of_mul_lt_mul_left (show a*0 < a*c by rw [← h,Int.mul_zero]; omega) (by omega)
  have ac : a ≤ c := by
    refine mn c hc ⟨-1-t,sameTrans st (swapLat e he a t c ha hc h),a,?_⟩
    rw [Int.mul_comm,← h]
    dsimp only [N,binaryNorm]
    rw [oddD e he]
    simp only [Int.natCast_one]
    expandInt
  rcases (reducedList e he a t c ha centered.1 centered.2 ac h).2 with ⟨rfl,ht⟩|⟨rfl,h0|h1⟩
  · left
    rw [ht] at st
    have eq : lat e.D 1 0 = oneI e.D := by
      funext x
      exact propext ⟨fun _ => inOne _ _,fun _ => ⟨x,(0,0),by simp [lin,add,mul]⟩⟩
    rwa [eq] at st
  · right; left
    rwa [qLat,← h0]
  · right; right
    rwa [barQ e he,← h1]
end H3
