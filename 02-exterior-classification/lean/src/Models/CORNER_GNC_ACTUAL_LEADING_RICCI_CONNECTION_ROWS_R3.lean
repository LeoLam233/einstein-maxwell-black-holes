import TOD2_CORNER_GNC_ACTUAL_INVERSE_AND_CHRISTOFFEL_R3

/-! C30R L2113 / L2119 / L2131. The only specialized connection
slots needed at the top delayed radial order, before discarding
any remainders, are exact actual written Christoffels. -/
namespace EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive
open scoped BigOperators
noncomputable section
set_option autoImplicit false

def gncActualConnectionLowerTerm (g:Cov2) (x:SpaceTimeModel) (a i j:GIx) : ℝ :=
  chartPartial (fun z=>g z a j) x i+chartPartial (fun z=>g z a i) x j-
    chartPartial (fun z=>g z i j) x a

theorem gnc_written_true_upper_radial_connection
    (a0 b0 c0 h11 h12 h22:SpaceTimeModel→ℝ) (x:SpaceTimeModel)
    (d:gncScreenDet (h11 x) (h12 x) (h22 x)≠0) (i j:GIx) :
    let g := gncWrittenMetric a0 b0 c0 h11 h12 h22
    let Q := (g x)⁻¹
    christoffel g x 1 i j=
      (gncActualConnectionLowerTerm g x 0 i j-
        Q 1 1*chartPartial (fun z=>g z i j) x 1+
        Q 1 2*gncActualConnectionLowerTerm g x 2 i j+
        Q 1 3*gncActualConnectionLowerTerm g x 3 i j)/2 := by
  let g := gncWrittenMetric a0 b0 c0 h11 h12 h22
  have I : (g x)⁻¹=gncInvMat (a0 x) (b0 x) (c0 x) (h11 x) (h12 x) (h22 x) :=
    gnc_true_matrix_inverse _ _ _ _ _ _ d
  have C := gnc_written_radial_row_derivative_zero a0 b0 c0 h11 h12 h22 x
  dsimp only
  change christoffel g x 1 i j=
      (gncActualConnectionLowerTerm g x 0 i j-
        (g x)⁻¹ 1 1*chartPartial (fun z=>g z i j) x 1+
        (g x)⁻¹ 1 2*gncActualConnectionLowerTerm g x 2 i j+
        (g x)⁻¹ 1 3*gncActualConnectionLowerTerm g x 3 i j)/2
  unfold christoffel gncActualConnectionLowerTerm
  rw [I]
  simp [Fin.sum_univ_four,gncInvMat,g,C]
  ring

theorem gnc_written_true_upper_radial_lower_radial_connection
    (a0 b0 c0 h11 h12 h22:SpaceTimeModel→ℝ) (x:SpaceTimeModel)
    (d:gncScreenDet (h11 x) (h12 x) (h22 x)≠0) (i:GIx) :
    let g := gncWrittenMetric a0 b0 c0 h11 h12 h22
    let Q := (g x)⁻¹
    christoffel g x 1 1 i=
      (chartPartial (fun z=>g z 0 i) x 1+
        Q 1 2*chartPartial (fun z=>g z 2 i) x 1+
        Q 1 3*chartPartial (fun z=>g z 3 i) x 1)/2 := by
  dsimp only
  rw [gnc_written_true_upper_radial_connection a0 b0 c0 h11 h12 h22 x d]
  simp only [gncActualConnectionLowerTerm,
    gnc_written_radial_row_derivative_zero,gnc_written_radial_column_derivative_zero,
    sub_zero,add_zero,mul_zero]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_written_true_upper_radial_connection
#print axioms EMClassification.WedgeEdge.gnc_written_true_upper_radial_lower_radial_connection
