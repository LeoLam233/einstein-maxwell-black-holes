import TOD2_CORNER_GNC_TRUE_ANGULAR_RICCI_LEADING_PRODUCTS_CANCEL
import TOD2_CORNER_GNC_ACTUAL_INVERSE_RADIAL_LEADING_FACTORS_R2

/-! True normalized Gaussian-null inverse on the original sheet
and its exceptional Christoffel symbols at derivative order m−1.
Here the residual 4×4 matrix is the true leading coefficient of
∂r∂v g; its radial and time slots vanish in this round. -/
namespace EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive
open scoped BigOperators
noncomputable section
set_option autoImplicit false

theorem gnc_actual_sheet_inverse_reads_null_time_and_radial
    (f h2 h3 g22 g23 g33:SpaceTimeModel→ℝ) (x:SpaceTimeModel)
    (r0:axisRead 1 x=0) (S:gncScreenDet (g22 x) (g23 x) (g33 x)≠0) :
    let Q := (gncActualRadialMetric f h2 h3 g22 g23 g33 x)⁻¹
    (∀ i:GIx,Q 0 i=if i=1 then 1 else 0) ∧
    (∀ i:GIx,Q i 1=if i=0 then 1 else 0) ∧ Q 1 2=0 ∧ Q 1 3=0 := by
  unfold gncActualRadialMetric gncWrittenMetric
  dsimp only
  simp only [r0,zero_mul]
  rw [gnc_true_matrix_inverse _ _ _ _ _ _ S]
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [gncInvMat]
  · intro i
    fin_cases i <;> simp [gncInvMat]
  · simp [gncInvMat]
  · simp [gncInvMat]

def gncSheetLeadingConnectionVariation (Q D:GMat) (a i j:GIx) : ℝ :=
  (∑ b:GIx,Q a b*
    ((if i=1 then D b j else 0)+(if j=1 then D b i else 0)-
      (if b=1 then D i j else 0)))/2

theorem gnc_sheet_leading_connection_variation_support
    (Q D:GMat) (row:∀ i:GIx,Q 0 i=if i=1 then 1 else 0)
    (col:∀ i:GIx,Q i 1=if i=0 then 1 else 0)
    (r2:Q 1 2=0) (r3:Q 1 3=0)
    (d0r:∀ i:GIx,D 0 i=0) (d1r:∀ i:GIx,D 1 i=0)
    (d0c:∀ i:GIx,D i 0=0) (d1c:∀ i:GIx,D i 1=0) :
    ∀ a i j:GIx,¬gncPossibleExceptionalVariation a i j→
      gncSheetLeadingConnectionVariation Q D a i j=0 := by
  intro a i j H
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp_all [gncPossibleExceptionalVariation,gncScreenSlot,gncSheetLeadingConnectionVariation,
      Fin.sum_univ_four]

theorem gnc_sheet_leading_connection_time_angular_exact
    (Q D:GMat) (row:∀ i:GIx,Q 0 i=if i=1 then 1 else 0)
    (i j:GIx) (hi:gncScreenSlot i) (hj:gncScreenSlot j) :
    gncSheetLeadingConnectionVariation Q D 0 i j=-D i j/2 := by
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    simp [gncSheetLeadingConnectionVariation,row]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_sheet_inverse_reads_null_time_and_radial
#print axioms EMClassification.WedgeEdge.gnc_sheet_leading_connection_variation_support
#print axioms EMClassification.WedgeEdge.gnc_sheet_leading_connection_time_angular_exact
