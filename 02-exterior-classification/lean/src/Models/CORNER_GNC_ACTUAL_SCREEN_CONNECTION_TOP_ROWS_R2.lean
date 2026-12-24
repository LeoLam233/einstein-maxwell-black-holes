import TOD2_CORNER_GNC_ACTUAL_LEADING_RICCI_CONNECTION_ROWS_R3

/-! C30R L2113–L2117: screen lower-radial Christoffels after
using the *true* written inverse and exact constant null row.
The three factors which kill the exceptional order in Ricci
products are tested on the same sheet. -/
namespace EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive
open scoped BigOperators
noncomputable section
set_option autoImplicit false

theorem gnc_actual_upper_screen_lower_radial_connection
    (a b c h11 h12 h22:SpaceTimeModel→ℝ) (x:SpaceTimeModel)
    (D:gncScreenDet (h11 x) (h12 x) (h22 x)≠0)
    (i j:GIx) (hi:i=2∨i=3) :
    let g := gncWrittenMetric a b c h11 h12 h22
    christoffel g x i 1 j =
      (((g x)⁻¹) i 2*chartPartial (fun z=>g z 2 j) x 1+
       ((g x)⁻¹) i 3*chartPartial (fun z=>g z 3 j) x 1)/2 := by
  let g := gncWrittenMetric a b c h11 h12 h22
  have I : (g x)⁻¹=gncInvMat (a x) (b x) (c x) (h11 x) (h12 x) (h22 x) :=
    gnc_true_matrix_inverse _ _ _ _ _ _ D
  have R := gnc_written_radial_row_derivative_zero a b c h11 h12 h22 x
  have C := gnc_written_radial_column_derivative_zero a b c h11 h12 h22 x
  change christoffel g x i 1 j=_
  unfold christoffel
  rw [I]
  rcases hi with rfl|rfl <;>
    simp [Fin.sum_univ_four,gncInvMat,g,R,C]

theorem gnc_actual_connection_time_trace_only_screen
    (a b c h11 h12 h22:SpaceTimeModel→ℝ) (x:SpaceTimeModel)
    (D:gncScreenDet (h11 x) (h12 x) (h22 x)≠0) :
    (∑ i:GIx,christoffel (gncWrittenMetric a b c h11 h12 h22) x i 0 i) =
      (h22 x*chartPartial h11 x 0+h11 x*chartPartial h22 x 0-
        2*h12 x*chartPartial h12 x 0)/(2*gncScreenDet (h11 x) (h12 x) (h22 x)) := by
  let g := gncWrittenMetric a b c h11 h12 h22
  have I : (g x)⁻¹=gncInvMat (a x) (b x) (c x) (h11 x) (h12 x) (h22 x) :=
    gnc_true_matrix_inverse _ _ _ _ _ _ D
  have R := gnc_written_radial_row_derivative_zero a b c h11 h12 h22 x
  have C := gnc_written_radial_column_derivative_zero a b c h11 h12 h22 x
  change (∑ i:GIx,christoffel g x i 0 i)=_
  unfold christoffel
  rw [Fin.sum_univ_four,Fin.sum_univ_four,Fin.sum_univ_four,Fin.sum_univ_four,Fin.sum_univ_four,I]
  simp [g,gncInvMat,gncWrittenMetric,gncMetricMat,chartPartial]
  ring

theorem gnc_actual_sheet_screen_mixed_time_connection_zero
    (a b c h11 h12 h22:SpaceTimeModel→ℝ) (x:SpaceTimeModel)
    (D:gncScreenDet (h11 x) (h12 x) (h22 x)≠0)
    (B:b x=0) (C:c x=0)
    (b2:chartPartial b x 2=0) (b3:chartPartial b x 3=0)
    (c2:chartPartial c x 2=0) (c3:chartPartial c x 3=0)
    (d11:chartPartial h11 x 0=0) (d12:chartPartial h12 x 0=0) (d22:chartPartial h22 x 0=0)
    (i j:GIx) (hi:i=2∨i=3) (hj:j=2∨j=3) :
    christoffel (gncWrittenMetric a b c h11 h12 h22) x i 0 j=0 := by
  have I := gnc_true_matrix_inverse (a x) (b x) (c x) (h11 x) (h12 x) (h22 x) D
  change (gncWrittenMetric a b c h11 h12 h22 x)⁻¹=_ at I
  unfold christoffel
  rw [I,B,C]
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    simp [Fin.sum_univ_four,gncInvMat,gncWrittenMetric,gncMetricMat,b2,b3,c2,c3,d11,d12,d22]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_upper_screen_lower_radial_connection
#print axioms EMClassification.WedgeEdge.gnc_actual_connection_time_trace_only_screen
#print axioms EMClassification.WedgeEdge.gnc_actual_sheet_screen_mixed_time_connection_zero
