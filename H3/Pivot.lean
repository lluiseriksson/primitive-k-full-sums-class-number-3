import H3.Caps
namespace H3

theorem increment : 4*slope < 31262342+14878602 := by decide
theorem starts :
    4*(5*slope-debt 5) ≤ 149420226+69156625 ∧
    4*(6*slope-debt 6) ≤ 181849129+84921635 ∧
    4*(7*slope-debt 7) ≤ 213938527+100428661 ∧
    4*(8*slope-debt 8) ≤ 245818291+115776409 := by decide

theorem propagate {g k m : Nat} (hm : k ≤ m)
    (hg : slope*m ≤ g + debt k) : (slope*k-debt k)*m ≤ g*k := by
  have a := Nat.mul_le_mul_right k hg
  rw [Nat.add_mul, Nat.mul_right_comm] at a
  rw [Nat.sub_mul]
  have b := Nat.mul_le_mul_left (debt k) hm
  omega

theorem debt_antitone {k l : Nat} (hk : k ≥ 5) (hl : k ≤ l) :
    0 < debt l ∧ debt l ≤ debt k ∧ debt k ≤ 3030790 := by
  unfold debt
  split <;> split <;> repeat first | omega | split

theorem word121 {n u s : Nat} (hu : s ≤ u) (hn : n ≤ u) :
    3*(s : Int) - 2*u ≤ min (s : Int) (2*s-2*n) + min (s : Int) (2*n) := by
  omega

theorem word22 {s n : Nat} :
    min (0 : Int) (2*s-3*n) ≤ -(2*(n : Int)) + s + min (2*(n : Int)-s) (s-n) := by
  omega

def dyadic (l : Nat) (close : Bool) :=
  18*l - (if close then 116 else 108)

theorem closeCosts : dyadic 8 true = 28 ∧ dyadic 8 false = 36 := by decide

theorem ternaryCosts :
    5*46*4*slope + 10*10^8 < 20*10^8 + 23*10^8 + 46*(99465213+61121364) ∧
    20*46*slope < 10*10^8+23*10^8+46*(99465213+61121364) := by decide

theorem oddCosts :
    6*46*slope < 9*10^8+23*(82082528+35414709) ∧
    8*46*slope + 6*10^8 < 36*10^8+46*(44200000+12001123) := by decide

theorem dyadicTwelve :
    5*368*slope < (dyadic 8 true+92)*10^8+92*(82082528+35414709) := by decide

theorem dyadicSix :
    2*(slope+3030790-2517312) < (yCost*100000) ∧ 2*(slope+2517312-2153207) < (yCost*100000) ∧
    2*(slope+2153207-1881325) < (yCost*100000) ∧ 2*slope < (yCost*100000) ∧
    dyadic 8 false*1000 < 368*yCost := by decide +kernel

theorem thinLosses :
    4*46*slope < 9*10^8+23*(44200000+12001123) ∧
    16*slope < 2*splitCost*100000+82082528+35414709 ∧
    15*1000 < 92*splitCost := by decide +kernel

end H3
