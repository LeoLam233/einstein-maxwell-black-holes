import TOD2_CORNER_GNC_ACTUAL_SCREEN_CONNECTION_TOP_ROWS_R2
import TOD2_CORNER_GNC_ACTUAL_SHEET_LEADING_CONNECTION_SUPPORT_R3

/-! The exact three geometric background zeros needed by the
actual angular Ricci term on the original null sheet. They use
the same physical ∂vγ=0, not a stationary ambient metric. -/
namespace EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open scoped BigOperators
noncomputable section
set_option autoImplicit false

theorem gnc_actual_written_connection_lower_swap
    (a b c h11 h12 h22:SpaceTimeModel→ℝ) (x:SpaceTimeModel) (l i j:Ix4) :
    let g := gncWrittenMetric a b c h11 h12 h22
    christoffel g x l i j=christoffel g x l j i := by
  let g := gncWrittenMetric a b c h11 h12 h22
  have S : (fun z=>g z i j)=(fun z=>g z j i) := by
    funext z
    fin_cases i <;> fin_cases j <;> rfl
  change christoffel g x l i j=christoffel g x l j i
  unfold christoffel
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [S]
  ring

theorem gnc_actual_original_three_sheet_zero_connections
    (f h2 h3 g22 g23 g33:SpaceTimeModel→ℝ) (x:SpaceTimeModel)
    (xr:axisRead 1 x=0) (S:gncScreenDet (g22 x) (g23 x) (g33 x)≠0)
    (H2:DifferentiableAt ℝ h2 x) (H3:DifferentiableAt ℝ h3 x)
    (d22:chartPartial g22 x 0=0) (d23:chartPartial g23 x 0=0) (d33:chartPartial g33 x 0=0) :
    let g := gncActualRadialMetric f h2 h3 g22 g23 g33
    (∀a b:Ix4,gncScreenSlot a→gncScreenSlot b→christoffel g x 1 a b=0) ∧
    (∀a b:Ix4,gncScreenSlot a→gncScreenSlot b→christoffel g x a b 0=0) ∧
    (∑ a:Ix4,christoffel g x a a 0)=0 := by
  let a := fun z=>axisRead 1 z*f z
  let b := fun z=>axisRead 1 z*h2 z
  let c := fun z=>axisRead 1 z*h3 z
  let g := gncWrittenMetric a b c g22 g23 g33
  have b0 : b x=0 := by dsimp [b];rw [xr,zero_mul]
  have c0 : c x=0 := by dsimp [c];rw [xr,zero_mul]
  have b2 : chartPartial b x 2=0 := by
    rw [gnc_actual_radial_factor_first h2 x xr H2]
    norm_num
  have b3 : chartPartial b x 3=0 := by
    rw [gnc_actual_radial_factor_first h2 x xr H2]
    norm_num
  have c2 : chartPartial c x 2=0 := by
    rw [gnc_actual_radial_factor_first h3 x xr H3]
    norm_num
  have c3 : chartPartial c x 3=0 := by
    rw [gnc_actual_radial_factor_first h3 x xr H3]
    norm_num
  have V := gnc_actual_sheet_inverse_reads_null_time_and_radial f h2 h3 g22 g23 g33 x xr S
  have z11 : ((g x)⁻¹) 1 1=0 := by
    have D := V.2.1 1
    change ((g x)⁻¹) 1 1=(if (1:Ix4)=0 then 1 else 0) at D
    simpa using D
  have z12 : ((g x)⁻¹) 1 2=0 := V.2.2.1
  have z13 : ((g x)⁻¹) 1 3=0 := V.2.2.2
  change (∀i j:Ix4,gncScreenSlot i→gncScreenSlot j→christoffel g x 1 i j=0) ∧
    (∀i j:Ix4,gncScreenSlot i→gncScreenSlot j→christoffel g x i j 0=0) ∧
      (∑ i:Ix4,christoffel g x i i 0)=0
  refine ⟨?_,?_,?_⟩
  · intro i j hi hj
    have R := gnc_written_true_upper_radial_connection a b c g22 g23 g33 x S i j
    change christoffel g x 1 i j=
      (gncActualConnectionLowerTerm g x 0 i j-
        ((g x)⁻¹) 1 1*chartPartial (fun z=>g z i j) x 1+
        ((g x)⁻¹) 1 2*gncActualConnectionLowerTerm g x 2 i j+
        ((g x)⁻¹) 1 3*gncActualConnectionLowerTerm g x 3 i j)/2 at R
    rw [R,z11,z12,z13,zero_mul,zero_mul,zero_mul,sub_zero,add_zero,add_zero]
    unfold gncActualConnectionLowerTerm
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · change (chartPartial b x 2+chartPartial b x 2-chartPartial g22 x 0)/2=0
      rw [b2,d22];norm_num
    · change (chartPartial c x 2+chartPartial b x 3-chartPartial g23 x 0)/2=0
      rw [c2,b3,d23];norm_num
    · change (chartPartial b x 3+chartPartial c x 2-chartPartial g23 x 0)/2=0
      rw [b3,c2,d23];norm_num
    · change (chartPartial c x 3+chartPartial c x 3-chartPartial g33 x 0)/2=0
      rw [c3,d33];norm_num
  · intro i j hi hj
    rw [gnc_actual_written_connection_lower_swap a b c g22 g23 g33 x i j 0]
    exact gnc_actual_sheet_screen_mixed_time_connection_zero a b c g22 g23 g33 x S
      b0 c0 b2 b3 c2 c3 d22 d23 d33 i j hi hj
  · have A : (∑ i:Ix4,christoffel g x i i 0)=∑ i:Ix4,christoffel g x i 0 i :=
      Finset.sum_congr rfl (fun i _=>gnc_actual_written_connection_lower_swap a b c g22 g23 g33 x i i 0)
    rw [A,gnc_actual_connection_time_trace_only_screen a b c g22 g23 g33 x S,d22,d23,d33]
    ring

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_original_three_sheet_zero_connections