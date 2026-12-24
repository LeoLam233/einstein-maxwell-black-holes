import C30RTod5TheTrueMarkedOuterAnnulusHasItsOriginalClockTimelikeThroughoutTheActualFlatCutoffR3
import C30RTod5EachTrueSignedOuterCoordinateReadsTheLiteralOldHarmonicOrbitAtItsOwnUnroundedPhysicalRadiusOnItsWholeOpenGermR2

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap WedgeEdge
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {M U:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace U][ChartedSpace SpaceModel U][IsManifold STModel ∞ M][IsManifold CutModel ∞ U]
  {H:ClassificationInput (M:=M) (S:=U)}{τ:ℝ}
local notation "Q" => (C30RBase H)

/-- The actual uncut original velocity on one harmonic orbit pays
the time direction used on the retained segment of either physical
copy. It is read in the very same harmonic Cartesian product as
the far switch, before any artificial coefficient deformation. -/
theorem c30rTod5_every_late_actual_harmonic_original_orbit_is_timelike_in_its_literal_unrotated_clock_velocity
    (N:RestActualOriginalPhysicalEndReceipt H τ)
    (k:OpenPartialHomeomorph Q SpaceModel)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(B:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF B):
    ∃ R:ℝ,∀q∈k.source,R<‖k q‖→
      let c:ℝ→M:=fun t=>(N.product (t,q)).val
      H.g (c 0) (velocity c 0) (velocity c 0)<0:=by
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  obtain ⟨r,rb,rp,rc,kt,eSrc,ks,ki,cut⟩:=AF
  obtain ⟨J,J0,S,SR,price⟩:=
    c30rTod5_the_actual_original_harmonic_retained_outer_end_pays_its_flat_metric_and_first_slots_in_one_physical_stationary_tube
      N r rc rp k kt cut ki
  let R:=max S (max 1 J)
  refine ⟨R,?_⟩
  intro q qs past c
  let y:=k q
  have yt:y∈k.target:=k.map_source qs
  have yp:0<‖y‖:=(zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_right _ _))).trans past
  have ys:S<‖y‖:=(le_max_left _ _).trans_lt past
  have Jy:J<‖y‖:=((le_max_right _ _).trans (le_max_right _ _)).trans_lt past
  let G:=restMassActualNativeSpacetimeTensorPull
    (fun z=>(restMassActualProductChartRead N.product k N.a⁻¹ z).val) H.g
  have er:|G (restTimeWrittenSlice (N.a*0) y) 0 0-originalRestFlatMetric 0 0|≤J/‖y‖:=
    ((price y ys (N.a*0)).2.2.1 0 0).1
  have less:J/‖y‖<1:=(div_lt_iff₀ yp).mpr (by simpa using Jy)
  have flat:originalRestFlatMetric 0 0= -1:=rfl
  have negative:G (restTimeWrittenSlice (N.a*0) y) 0 0<0:=by
    rw [flat] at er
    linarith only [(abs_le.mp er).2,less]
  let V:=fun z:SpaceTimeModel=>(restMassActualProductChartRead N.product k 1 z).val
  let z:=restTimeWrittenSlice 0 y
  have raw:restMassActualNativeSpacetimeTensorPull V H.g z 0 0<0:=by
    rw [c30rTod5_the_actual_original_clock_and_the_same_harmonic_time_give_exactly_the_same_native_metric_columns
      N k ki 0 y yt 0 0]
    exact mul_neg_of_pos_of_neg (mul_pos N.a0 N.a0) negative
  have dV:MDifferentiableAt STModel STModel V z:=by
    have hV:ContMDiffOn STModel STModel ∞ V (restActualGraphProjection ⁻¹' k.target):=
      (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn
        (rest_mass_actual_product_chart_read_smooth N.product k 1 N.productSmooth ki)
    have zs:z∈restActualGraphProjection ⁻¹' k.target:=by
      change restActualGraphProjection z∈k.target
      rw [show z=restTimeWrittenSlice 0 y from rfl,rest_actual_graph_projection_slice]
      exact yt
    exact (hV.contMDiffAt ((k.open_target.preimage restActualGraphProjection.continuous).mem_nhds zs)).mdifferentiableAt (by simp)
  let f:=fun t:ℝ=>restTimeWrittenSlice t y
  let A:=ContinuousLinearMap.toSpanSingleton ℝ (eAxis 0)
  have dA:HasFDerivAt f A 0:=by
    change HasFDerivAt (fun t:ℝ=>A t+restSpatialToSpaceTime y) A 0
    exact A.hasFDerivAt.add_const _
  have eq:c=V∘f:=by
    funext t
    change (N.product (t,q)).val=
      (N.product ((1:ℝ)*(f t) 0,k.symm (restActualGraphProjection (f t)))).val
    rw [show (f t) 0=t from (rest_time_written_slice_reads t y (0:Ix3)).1,
      show restActualGraphProjection (f t)=y from rest_actual_graph_projection_slice t y,
      one_mul,show k.symm y=q from k.left_inv qs]
  have v:velocity c 0=mfderiv STModel STModel V z (eAxis 0):=by
    have K:=((dV.hasMFDerivAt).comp 0 dA.hasMFDerivAt).mfderiv
    rw [eq]
    change mfderiv RModel STModel (V∘f) 0 (1:ℝ)=_
    change mfderiv RModel STModel (V∘f) 0=(mfderiv STModel STModel V z).comp A at K
    rw [K]
    change mfderiv STModel STModel V z ((1:ℝ) • eAxis 0)=_
    rw [one_smul]
  rw [v,congrFun eq 0]
  exact raw

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_late_actual_harmonic_original_orbit_is_timelike_in_its_literal_unrotated_clock_velocity
