import Mathlib.Tactic.Ring
namespace QuaternionBretter
variable {F : Type*} [CommRing F]
abbrev Q (F : Type*) := F × F × F × F
-- q = r + a*i + b*j + c*k; explicit left multiplication.
def Ileft (q : Q F) : Q F := (-q.2.1, q.1, -q.2.2.2, q.2.2.1)
def Jleft (q : Q F) : Q F := (-q.2.2.1, q.2.2.2, q.1, -q.2.1)
def negQ (q : Q F) : Q F := (-q.1,-q.2.1,-q.2.2.1,-q.2.2.2)
theorem i_two (q : Q F) : Ileft (Ileft q) = negQ q := by simp [Ileft,negQ]
theorem i_four (q : Q F) : Ileft (Ileft (Ileft (Ileft q))) = q := by simp [Ileft]
theorem j_two (q : Q F) : Jleft (Jleft q) = negQ q := by simp [Jleft,negQ]
theorem j_four (q : Q F) : Jleft (Jleft (Jleft (Jleft q))) = q := by simp [Jleft]
theorem anticommutation (q : Q F) : Ileft (Jleft q) = negQ (Jleft (Ileft q)) := by simp [Ileft,Jleft,negQ]
theorem i_injective : Function.Injective (Ileft : Q F → Q F) := by
  intro a b h
  have h' := congrArg (fun q => Ileft (Ileft (Ileft q))) h
  simpa only [i_four] using h'
-- Any even coordinate observable has an invariant sum under either operation.
def total (f : F → F) (q : Q F) := f q.1+f q.2.1+f q.2.2.1+f q.2.2.2
theorem i_total (f : F → F) (h : ∀ x, f (-x)=f x) (q : Q F) :
    total f (Ileft q) = total f q := by simp [total,Ileft,h]; ring
theorem j_total (f : F → F) (h : ∀ x, f (-x)=f x) (q : Q F) :
    total f (Jleft q) = total f q := by simp [total,Jleft,h]; ring
#print axioms i_four
#print axioms j_four
#print axioms anticommutation
#print axioms i_injective
#print axioms i_total
#print axioms j_total
end QuaternionBretter
