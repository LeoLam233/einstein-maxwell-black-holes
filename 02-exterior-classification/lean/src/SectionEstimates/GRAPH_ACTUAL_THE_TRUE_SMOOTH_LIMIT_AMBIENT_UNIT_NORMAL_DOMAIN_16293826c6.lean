import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_PHYSICAL_EXTENDED_GRAPH_NORMAL_IS_FULLY_SMOOTH_THROUGHOUT_ITS_TRUE_PRESSURE_ROOM_R2
import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_TRUE_TILTED_HEIGHT_NORMAL_IS_ORTHOGONAL_AND_ITS_PRESSURE_IS_THE_UNIT_PRICE_R2
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section

set_option maxHeartbeats 7500000 in
/-- Strict pressure of the actual limiting graph itself, in a
smooth Lorentz coordinate room, supplies an open ambient domain
of its own unit-normal formula. No extra extension of the lapse,
nor an independently given ambient positive pressure, is needed. -/
theorem actualGraph_the_positive_pressure_of_the_true_limit_owns_its_open_ambient_chart_and_actual_extended_normal
    (G : Cov2) (u : SpaceModel→ℝ) (O : Set SpaceModel) (W : Set SpaceTimeModel)
    (Oo : IsOpen O) (Wo : IsOpen W)
    (uS : ContDiffOn ℝ ∞ u O) (gS : ∀ i j,ContDiffOn ℝ ∞ (fun z=>G z i j) W)
    (gD : ∀ z∈W,(G z).det≠0)
    (surf : MapsTo (actualStationaryGraphWrittenInclusion u) O W) :
    let j := actualStationaryGraphWrittenInclusion u
    let x := fun z : SpaceTimeModel=>(actualAxisRepack z).2
    let p := actualGraphVerticalPhysicalSlope u
    (∀ y∈O,0<stationaryGraphPressure G p (j y)) →
    ∃ U : Set SpaceTimeModel,IsOpen U∧U⊆W∧ MapsTo x U O∧MapsTo j O U ∧
      (∀ z∈U,0<stationaryGraphPressure G p z) ∧
      ContDiffOn ℝ ∞ (stationaryGraphNormalCoord G p) U := by
  intro j x p positive
  let V := W∩x ⁻¹' O
  have xS : ContDiff ℝ ∞ x := contDiff_snd.comp actualAxisRepack.contDiff
  have VO : IsOpen V := Wo.inter (Oo.preimage xS.continuous)
  have dU : ContDiffOn ℝ ∞ (fderiv ℝ u) O := uS.fderiv_of_isOpen Oo (m:=∞) (by simp)
  have pS (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>p y i) V := by
    have E : EqOn (fun y=>p y i) ((fun a=>(fderiv ℝ u a) (endUnitAxis i))∘x) V :=
      fun y _=>actualGraph_same_regraph_actual_slope_in_Appendix_axis u (x y) i
    exact (((dU.clm_apply contDiffOn_const).comp xS.contDiffOn (fun _ Z=>Z.2))).congr E
  let Q := fun z=>(G z)⁻¹
  have QS (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>Q z i j) V :=
    actualMatrix_inverse_coefficient_contDiffOn V G (fun i j=>(gS i j).mono inter_subset_left)
      (fun z H=>gD z H.1) i j
  have first : ContDiffOn ℝ ∞ (fun z=>∑ i : Ix3,Q z 0 i.succ*p z i) V :=
    actualGraph_smooth_sum_of_native_coefficients_on_exact_room V Finset.univ _ (fun i _=>(QS 0 i.succ).mul (pS i))
  have second : ContDiffOn ℝ ∞ (fun z=>∑ i : Ix3,∑ j : Ix3,Q z i.succ j.succ*p z i*p z j) V :=
    actualGraph_smooth_sum_of_native_coefficients_on_exact_room V Finset.univ _ (fun i _=>
      actualGraph_smooth_sum_of_native_coefficients_on_exact_room V Finset.univ _ (fun j _=>((QS i.succ j.succ).mul (pS i)).mul (pS j)))
  have pressure : ContDiffOn ℝ ∞ (stationaryGraphPressure G p) V :=
    ((contDiffOn_const.sub (QS 0 0)).add (contDiffOn_const.mul first)).sub second
  let U := V∩(stationaryGraphPressure G p) ⁻¹' Ioi 0
  have UO : IsOpen U := pressure.continuousOn.isOpen_inter_preimage VO isOpen_Ioi
  have Pos : ∀ z∈U,0<stationaryGraphPressure G p z := fun _ Z=>Z.2
  have incl : U⊆W := fun _ Z=>Z.1.1
  refine ⟨U,UO,incl,(fun _ Z=>Z.1.2),?_,Pos,?_⟩
  · intro y Y
    refine ⟨⟨surf Y,?_⟩,positive y Y⟩
    change (actualAxisRepack (actualAxisRepack.symm (u y,y))).2∈O
    rw [actualAxisRepack.apply_symm_apply]
    exact Y
  · exact actualGraph_the_written_same_normal_is_smooth_on_its_own_bare_positive_pressure_room
      G p U (fun i j=>(gS i j).mono incl) (fun i=>(pS i).mono inter_subset_left)
      (fun z Z=>gD z (incl Z)) Pos
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_the_positive_pressure_of_the_true_limit_owns_its_open_ambient_chart_and_actual_extended_normal
