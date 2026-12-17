import H3.Caps
namespace H3
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

macro "expandInt" : tactic => `(tactic| (simp only [Int.two_mul, Int.pow_succ,Int.pow_zero, Int.one_mul, Int.mul_one,
    Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg] at *; (try simp only [
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at *); (repeat' first | constructor | omega)))

def binaryNorm (t c a b : Int) := a*a+t*a*b-c*b*b

theorem productNorm (t c a b e f : Int) :
    binaryNorm t c (a*e+c*b*f) (a*f+b*(e+t*f)) =
      binaryNorm t c a b * binaryNorm t c e f := by
  dsimp only [binaryNorm]
  expandInt

theorem idealMinors (t c a b e f : Int) :
    let D := a*f-b*e
    let E := a*(e+t*f)-c*b*f
    a*(a+t*b)-b*(c*b) = binaryNorm t c a b ∧
    e*(e+t*f)-f*(c*f) = binaryNorm t c e f ∧
    a*(e+t*f)-b*(c*f) = E ∧
    (c*b)*f-(a+t*b)*e = t*D-E ∧
    (c*b)*(e+t*f)-(a+t*b)*(c*f) = -c*D := by
  dsimp only [binaryNorm]
  expandInt

theorem residueKey (t c a b e f : Int) :
    let x := a*e+c*b*f
    let y := a*f+b*(e+t*f)
    x*(e+t*f)-c*y*f = a*binaryNorm t c e f ∧
    y*e-x*f = b*binaryNorm t c e f := by
  dsimp only [binaryNorm]
  expandInt

abbrev Z := Int × Int
def neg (x : Z) : Z := (-x.1,-x.2)
def add (x y : Z) : Z := (x.1+y.1,x.2+y.2)
def mul (D : Nat) (x y : Z) : Z :=
  (x.1*y.1+(-(((D+D%2)/4:Nat):Int))*x.2*y.2,x.1*y.2+x.2*y.1+((D%2:Nat):Int)*x.2*y.2)
def N (D : Nat) (x : Z) : Int := binaryNorm (D%2:Nat) (-(((D+D%2)/4:Nat):Int)) x.1 x.2
def conj (D : Nat) (x : Z) : Z := (x.1+((D%2:Nat):Int)*x.2,-x.2)

theorem normStep (d : Nat) (x y : Z) : N d (mul d x y) = N d x * N d y := by
  dsimp only [N,binaryNorm,mul]
  expandInt

def primeOf (d : Nat) : Int := if d ≤ 31 then 2 else 3
def rootOf (_d : Nat) : Int := 0
def gamma (d : Nat) : Z := (match d with
  | 23 => -2
  | 59 => 3
  | 83 => -3
  | _ => 0,1)

def commonIndex (d : Nat) (x y : Z) :=
  let v := mul d x (conj d y)
  Nat.gcd (Nat.gcd (N d x).natAbs (N d y).natAbs) (Nat.gcd v.1.natAbs v.2.natAbs)
end H3
