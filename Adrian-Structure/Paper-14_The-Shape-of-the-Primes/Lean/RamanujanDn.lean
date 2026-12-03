-- RamanujanDn.lean — 15.10.2026, Anna. Lean-Kern. Spektrum der Dₙ-Wurzelpolytop-Graphen (Paper § 5: „D5 Ramanujan, letzter seiner Familie").
-- Ecken: Vektoren mit genau zwei Einträgen ±1; Kante ⇔ Skalarprodukt 1 (Abstand² = 2). Alles im Kern erzeugt, keine Tabelle.
import Std
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Dn
def pairsIdx (n : Nat) : List (Nat × Nat) := (List.range n).flatMap (fun i => ((List.range n).filter (fun j => i < j)).map (fun j => (i, j)))
def mkVec (n i j : Nat) (s t : Int) : List Int := (List.range n).map (fun k => if k == i then s else if k == j then t else 0)
def verts (n : Nat) : List (List Int) := (pairsIdx n).flatMap (fun ij => [mkVec n ij.1 ij.2 1 1, mkVec n ij.1 ij.2 1 (-1), mkVec n ij.1 ij.2 (-1) 1, mkVec n ij.1 ij.2 (-1) (-1)])
def dot (v w : List Int) : Int := (List.zipWith (· * ·) v w).foldl (· + ·) 0
def adjRow (V : List (List Int)) (v : List Int) : List Int := V.map (fun w => if dot v w = 1 then 1 else 0)
def adj (n : Nat) : List (List Int) := let V := verts n; V.map (adjRow V)
def matVec (A : List (List Int)) (x : List Int) : List Int := A.map (fun row => dot row x)
def transpose (A : List (List Int)) : List (List Int) := match A with
  | [] => [] | r :: _ => (List.range r.length).map (fun j => A.map (fun row => row.getD j 0))
def matMul (A B : List (List Int)) : List (List Int) := let Bt := transpose B; A.map (fun row => Bt.map (fun col => dot row col))
def shift (A : List (List Int)) (lam : Int) : List (List Int) := (List.range A.length).map (fun i => (List.range A.length).map (fun j => (A.getD i []).getD j 0 - (if i == j then lam else 0)))
def zero (m : Nat) : List (List Int) := (List.range m).map (fun _ => (List.range m).map (fun _ => 0))
def degree (A : List (List Int)) : Int := (A.getD 0 []).foldl (· + ·) 0
def polyProd (A : List (List Int)) (lams : List Int) : List (List Int) := lams.foldl (fun M lam => matMul M (shift A lam)) (shift A 0 |>.map (fun row => row.map (fun _ => 0)) |> fun _ => (List.range A.length).map (fun i => (List.range A.length).map (fun j => if i == j then (1:Int) else 0)))
-- Grad, Eckenzahl
theorem d5_grad : (verts 5).length = 40 ∧ degree (adj 5) = 12 := by decide
theorem d6_grad : (verts 6).length = 60 ∧ degree (adj 6) = 16 := by decide
-- D5: (A−12)(A−6)(A−2)A(A+2)(A+4) = 0 ⇒ jedes λ ∈ {12, 6, 2, 0, −2, −4} ⇒ nichttriviales max|λ| = 6, und 6² = 36 ≤ 44 = (2√11)²: Ramanujan.
theorem d5_annihilator : polyProd (adj 5) [12, 6, 2, 0, -2, -4] = zero 40 := by decide +kernel
theorem d5_ramanujan_schranke : (6:Int)*6 ≤ 4*(12-1) ∧ (4:Int)*4 ≤ 4*(12-1) := by decide
-- D4: (A−8)(A−4)A(A+2)(A+4) = 0, 4² = 16 ≤ 28: Ramanujan.
theorem d4_annihilator : polyProd (adj 4) [8, 4, 0, -2, -4] = zero 24 := by decide +kernel
theorem d4_ramanujan_schranke : (4:Int)*4 ≤ 4*(8-1) := by decide
-- D6: expliziter Eigenvektor zu λ = 8 ≠ 16, und 8² = 64 > 60 = (2√15)²: NICHT Ramanujan. D7: λ = 10, 100 > 76.
def v6 : List Int := [-1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def v7 : List Int := [-1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem d6_eigen8 : matVec (adj 6) v6 = v6.map (· * 8) ∧ v6.any (fun x => decide (x ≠ 0)) = true := by decide +kernel
theorem d6_nicht_ramanujan : (8:Int)*8 > 4*(16-1) := by decide
theorem d7_eigen10 : matVec (adj 7) v7 = v7.map (· * 10) ∧ v7.any (fun x => decide (x ≠ 0)) = true := by decide +kernel
theorem d7_nicht_ramanujan : (10:Int)*10 > 4*(20-1) := by decide
end Dn
#print axioms Dn.d5_annihilator
#print axioms Dn.d4_annihilator
#print axioms Dn.d6_eigen8
#print axioms Dn.d7_eigen10
#print axioms Dn.d5_grad
