import C30RSeatSpin.OriginalPhysicalTheSameActualRetainedFilledPageSuppliesItsOriginalComparisonLAndAllTrueUnchangedContactRoomsR6
import C30RTod6TheTrueBaseMetricUnitNormalOfTheSameFiniteEndGraphReadsExactlyItsSharpGraphLapseTimesItsOwnCubeRoot
import C30RSeatHorizontalFullConormal
import C30RSeatHorizontalContactPressure

/-! On the genuine retained positive comparison sphere, the native
pressure expression in the contact estimate is the original physical
base-metric Killing lapse of the SAME graph. The original canonical
tensor, its true four-dimensional derivative and the base unit normal
all use one original event. No restriction to s<1 or division by a
vanishing factor is used. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S B : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace B]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel B]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [IsManifold CutModel ∞ B]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

theorem c30rTod2_the_same_retained_native_comparison_height_pays_its_exact_base_normal_and_physical_Killing_lapse_from_its_own_centered_pressure
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Qe : ActualNormalizedErnstPotentials H)
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (P : OpenPartialHomeomorph (C30RBase H) B) (p : C30RBase H) (pP : p∈P.source)
    (s : ℝ) (ss : s∈Icc (0:ℝ) 1) (u : B→ℝ)
    (ad : (F.nativeSharp s).pressureAdmissible 0 u)
    (uc : ContDiffOn ℝ 2 (u∘(A.chart (P p)).symm) (A.chart (P p)).target)
    (raw : ∀ m∈H.outside,c30rOriginalF H m<1) :
    letI := H.actualOrbitChartedSpace
    let x := P p
    let y := A.chart x x
    let w := u∘(A.chart x).symm
    let j := actualGraphTiltedRepackImmersion w
    let z := j y
    let G := (F.nativeSharp s).metricAt 0 x
    let f := actualFillingNativeGraphSlope A u x
    let pc := actualFillingCenteredNativePressure A (F.nativeSharp s) 0 x w
    let m := c30rSourceRoom D p z
    let J := mfderiv STModel STModel (c30rSourceRoom D p) z
    let nSharp := J (stationaryGraphNormalCoord G f z)
    let nBase := (c30rGlobalL Qe s m)^(-(1/3):ℝ) • nSharp
    let L := c30rTod2OriginalStationaryComparisonL D Qe s (P.symm x)
    y=(extChartAt CutModel p) p →
    G z=c30rGSharpFromOriginal D Qe p s z →
    m=(D.product (u x,p)).val ∧ 0<pc ∧
    c30rGlobalSharpTensor Qe s m nSharp nSharp= -1 ∧
    c30rGlobalBaseTensor Qe s m nBase nBase= -1 ∧
    (∀ v,c30rGlobalBaseTensor Qe s m nBase (J (fderiv ℝ j y v))=0) ∧
    -c30rGlobalBaseTensor Qe s m nBase (H.T m)=L^(1/3:ℝ)/Real.sqrt pc ∧
    |c30rGlobalBaseTensor Qe s m nBase (H.T m)|=L^(1/3:ℝ)/Real.sqrt pc := by
  letI := H.actualOrbitChartedSpace
  intro x y w j z G f pc m J nSharp nBase L yread read
  let E := extChartAt CutModel p
  let z₀ := actualFillingNativeADMRead x y
  have yp : y∈(A.chart x).target := (A.chart x).map_source (A.memSource x)
  have Yp : y∈E.target := yread.symm ▸ E.map_source (mem_extChartAt_source p)
  have Yx : (A.chart x).symm y=x := (A.chart x).left_inv (A.memSource x)
  have Yq : E.symm y=p := by rw [yread,E.left_inv (mem_extChartAt_source p)]
  have zz : z=actualAxisRepack.symm (u x,y) := by
    change actualAxisRepack.symm (w y,y)=_
    rw [show w y=u x by exact congrArg u Yx]
  have zread : (actualAxisRepack z).2=y := by rw [zz,ContinuousLinearEquiv.apply_symm_apply]
  have z₀read : (actualAxisRepack z₀).2=y := by
    change (actualAxisRepack (actualAxisRepack.symm ((0:ℝ),y))).2=y
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have mz : m=(D.product (u x,p)).val := by
    change (D.product ((actualAxisRepack z).1,E.symm (actualAxisRepack z).2)).val=_
    rw [zz,ContinuousLinearEquiv.apply_symm_apply,Yq]
  have inside : c30rInsideSource H p z := by
    change (actualAxisRepack z).2∈E.target
    simpa only [zread] using Yp
  have out : m∈H.outside := by rw [mz]; exact (D.product _).property
  have Z : 0<c30rGlobalL Qe s m := c30rTrueGlobalLPositive Qe s ss m (raw m out)
  have geom : L=c30rGlobalL Qe s m := by
    have e₀ := c30rTod2_the_literal_original_L_on_the_quotient_reads_the_identical_scalar_at_every_true_stationary_time
      D Qe p s (u x) y Yp
    rw [Yq,←zz] at e₀
    change c30rTod2OriginalStationaryComparisonL D Qe s (P.symm (P p))=_
    rw [P.left_inv pP]
    exact e₀
  have mt : G z=G z₀ := by
    unfold G ActualFillingNativeADMAtlas.metricAt
    rw [zread,z₀read]
  have ft : f z=f z₀ := by
    unfold f actualFillingNativeGraphSlope
    rw [zread,z₀read]
  have pc₀ : pc=stationaryGraphPressure G f z₀ := rfl
  have pcZ : stationaryGraphPressure G f z=pc := by
    rw [pc₀,stationaryGraphPressure,stationaryGraphPressure,mt,ft]
  have pp : 0<pc := ad x y yp
  have pn : 0<stationaryGraphPressure G f z := pcZ.symm ▸ pp
  have sy : (G z).transpose=G z := by
    rw [read]
    exact c30rPhysicalSharp_symmetric D Qe p s z
  have dn : IsUnit (G z).det := c30rPressure_forces_metric_nonsingular G f z pn
  have actual (a b : SpaceTimeModel) :
      chartB G z a b=c30rGlobalSharpTensor Qe s m (J a) (J b) := by
    rw [chartB_eval,read,←chartB_eval]
    exact c30rTrueSharpChartAllTangentRead D Qe p s z inside a b
  have tu : c30rGlobalSharpTensor Qe s m nSharp nSharp= -1 :=
    (actual _ _).symm.trans (c30rEveryTangentReadsRaisedNormal G f z sy pn).1
  obtain ⟨un,pairs,_,bl⟩ :=
    C30RSeatEnds.c30rTod6_at_a_true_material_event_the_actual_base_unit_normal_is_the_conformally_rescaled_sharp_normal_and_reads_the_same_physical_lapse
      Qe s m nSharp Z tu
  have K : J (eAxis 0)=H.T m := c30rSourceClockIsOriginal D p z inside
  have sLap : -c30rGlobalSharpTensor Qe s m nSharp (H.T m)=(Real.sqrt pc)⁻¹ := by
    rw [←K,←actual]
    exact pcZ ▸ c30rSharpMeasuredLapse G f z sy dn
  have bLap : -c30rGlobalBaseTensor Qe s m nBase (H.T m)=L^(1/3:ℝ)/Real.sqrt pc := by
    change -c30rGlobalBaseTensor Qe s m ((c30rGlobalL Qe s m)^(-(1/3):ℝ) • nSharp) (H.T m)=_
    rw [bl,sLap,geom]
    exact (div_eq_mul_inv _ _).symm
  have bpos : 0≤L^(1/3:ℝ)/Real.sqrt pc :=
    (div_pos (Real.rpow_pos_of_pos (geom.symm ▸ Z) _) (Real.sqrt_pos.mpr pp)).le
  have dw : DifferentiableAt ℝ w y := (uc.contDiffAt ((A.chart x).open_target.mem_nhds yp)).differentiableAt (by simp)
  have h (v : SpaceModel) :
      chartB G z (stationaryGraphNormalCoord G f z) (fderiv ℝ j y v)=0 := by
    rw [actualGraph_same_tilted_repack_immersion_true_differential w y v dw,
      actualGraph_written_same_physical_normal_lowering G f z sy dn]
    have row : f z=(fun i=>fderiv ℝ w y (endUnitAxis i)) := by
      funext i
      change fderiv ℝ w (actualAxisRepack z).2 (endUnitAxis i)=fderiv ℝ w y (endUnitAxis i)
      rw [zread]
    rw [row,c30rLead14_actual_graph_conormal_coordinates_read_native_derivative,sub_self,neg_zero,zero_div]
  refine ⟨mz,pp,tu,un,(fun v=>pairs _ ((actual _ _).symm.trans (h v))),bLap,?_⟩
  rw [←abs_neg,bLap,abs_of_nonneg bpos]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_retained_native_comparison_height_pays_its_exact_base_normal_and_physical_Killing_lapse_from_its_own_centered_pressure