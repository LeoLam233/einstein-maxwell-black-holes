import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! C30R L5474–5480. The radial and sphere factors are the
same diagonal two-dimensional metric g=(epsilon f,1/f),
with the varying coordinate in slot 1. Both the inverse
and the differentiated connection are the real factor data. -/
namespace EMClassification.KNConverse
open scoped BigOperators
noncomputable section
set_option autoImplicit false
abbrev KIx2 := Fin 2

def knTwoBlockMetric (ε f:ℝ) (i j:KIx2) : ℝ :=
  if i=j then if i=0 then ε*f else 1/f else 0

def knTwoBlockInv (ε f:ℝ) (i j:KIx2) : ℝ :=
  if i=j then if i=0 then ε/f else f else 0

def knTwoBlockMetricFirst (ε f df:ℝ) (k i j:KIx2) : ℝ :=
  if k=1 ∧ i=j then if i=0 then ε*df else -df/f^2 else 0

def knTwoBlockChristoffel (ε f df:ℝ) (k i j:KIx2) : ℝ :=
  if k=0 then
    if i≠j then df/(2*f) else 0
  else if i=j then if i=0 then -(ε*f*df)/2 else -df/(2*f) else 0

def knTwoBlockChristoffelFirst (ε f df ddf:ℝ) (d k i j:KIx2) : ℝ :=
  if d=0 then 0 else
  if k=0 then
    if i≠j then (ddf*f-df^2)/(2*f^2) else 0
  else if i=j then
    if i=0 then -ε*(df^2+f*ddf)/2 else -(ddf*f-df^2)/(2*f^2)
  else 0

def knTwoBlockRicci (ε f df ddf:ℝ) (i j:KIx2) : ℝ :=
  let G := knTwoBlockChristoffel ε f df
  let DG := knTwoBlockChristoffelFirst ε f df ddf
  ∑ k:KIx2,(DG k k i j-DG j k k i+(∑ l:KIx2,(G k k l*G l i j-G k j l*G l k i)))

theorem kn_sZero_two_block_inverse_exact
    (ε f:ℝ) (e:ε^2=1) (h:f≠0) (i j:KIx2) :
    ∑ k:KIx2,knTwoBlockMetric ε f i k*knTwoBlockInv ε f k j=
      if i=j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [knTwoBlockMetric,knTwoBlockInv]
  all_goals field_simp [h]
  all_goals ring_nf
  all_goals simp [e]

theorem kn_sZero_two_block_genuine_connection_stencil
    (ε f df:ℝ) (e:ε^2=1) (h:f≠0) (k i j:KIx2) :
    (∑ l:KIx2,knTwoBlockInv ε f k l*
      (knTwoBlockMetricFirst ε f df i l j+knTwoBlockMetricFirst ε f df j l i-
       knTwoBlockMetricFirst ε f df l i j))/2 =
      knTwoBlockChristoffel ε f df k i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [knTwoBlockInv,knTwoBlockMetricFirst,knTwoBlockChristoffel] <;>
    field_simp [h] <;> ring_nf <;> simp [e]

theorem kn_sZero_actual_radial_and_sphere_formula
    (ε f df ddf:ℝ) (h:f≠0) (i j:KIx2) :
    knTwoBlockRicci ε f df ddf i j=(-ddf/2)*knTwoBlockMetric ε f i j := by
  fin_cases i <;> fin_cases j <;>
    simp [knTwoBlockRicci,knTwoBlockChristoffelFirst,knTwoBlockChristoffel,
      knTwoBlockMetric] <;> field_simp [h] <;> ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_sZero_two_block_inverse_exact
#print axioms EMClassification.KNConverse.kn_sZero_two_block_genuine_connection_stencil
#print axioms EMClassification.KNConverse.kn_sZero_actual_radial_and_sphere_formula
