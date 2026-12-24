import C30RTod5TheOriginalPeriodicGaussianRoomItselfPaysAllSixMeasuredSlotsAndItsStrictAngularMetricAndRadialInversePricesR4
import C30RTod5TheOriginalCompactAngularBodyChoosesOneDepthAndOneSetOfNativeMetricPricesWithoutChangingAnyChartR5
import C30RSeatEndsTheActuallyNormalizedOrdinaryGeneratorAndItsTrueEinsteinMaxwellTaylorRoomOwnOnePositiveCountingPacketWithTheLiteralSamePhysicalZeroTimeWriterAndNativeLogRadius

namespace EMClassification.Tod4
open Set Filter Function Topology Metric Matrix C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- The coefficient price on the literal native chart at an actual
angle of the same material J. The witness retains the reading of
both original angular coordinates; a different end model is not
an admissible witness. -/
def C30RTod5OrdinaryNativeMeasuredClockCoefficients
    {C:Type*} [TopologicalSpace C]
    (H:ClassificationInput (M:=M) (S:=S)) (J:ℝ→ℝ×C→M)
    (κ width m A:ℝ) (y:C) : Prop :=
  ∃ e:OpenPartialHomeomorph C (ℝ×ℝ), y∈e.source ∧
    let K:=actualSingleNullCollarRead
    let Y:=fun z:SpaceTimeModel=>J (K z).1 ((K z).2.1,e.symm (K z).2.2)
    let g:=restMassActualNativeSpacetimeTensorPull Y H.g
    ∀ z:SpaceTimeModel,(K z).1∈Ioo (0:ℝ) width→(K z).2.2=e y→
      let r:=axisRead 1 z
      ∃ f h₂ h₃ p q s:ℝ,
        PhysicalRegularAt Y z ∧ 0<gncScreenDet p q s ∧
        g z=gncMetricMat (r*(-2*κ+r*f)) (r*h₂) (r*h₃) p q s ∧
        (∀ i j,|gncMetricMat f h₂ h₃ p q s i j|≤A) ∧
        |gncActualRadialQuadratic f h₂ h₃ p q s|≤A ∧
        ∀ u:ℝ×ℝ,m*‖u‖^2≤p*u.1^2+2*q*u.1*u.2+s*u.2^2

/-- Simultaneously bound all six coefficients and the inverse radial
coefficient on one end of the actual R20. Positivity is for the same
true angular screen of that normalized counting writer. The common
radius and constants are obtained from compactness of its original
label component, not supplied as additional end data. -/
theorem c30rTod5_the_actual_normalized_counted_ordinary_writer_pays_all_its_same_angle_coefficients_with_one_common_native_coercive_price
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet} (c:edgeComponents R.sectionSet)
    (up:Bool) (p κ:ℝ) (pp:0<p) (D:PhysicalReferenceForOneOriginalMark R c)
    (ch:ChartedSpace (ℝ×ℝ) ↥c.val) (u:↥c.val→ℝ)
    (V:ℝ×↥c.val→M) (N:(w:ℝ×↥c.val)→TVec (V w))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up p ch D.P u V N κ) :
    let Q:=if up then H else H.horizonTimeReverse
    let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
    ∃ a d A:ℝ,0<a ∧ 0<d ∧ 1≤A ∧
      ∀ y:↥c.val,C30RTod5OrdinaryNativeMeasuredClockCoefficients H J κ a d A y := by
  classical
  intro Q J
  let C:=↥c.val
  letI : ChartedSpace (ℝ×ℝ) C := ch
  letI : T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  letI : CompactSpace C := by
    obtain ⟨l,cl⟩:=c.property
    apply isCompact_iff_compactSpace.mp
    exact cl ▸ ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space
      R.sectionSet R.mixed).2.1 l).2.1
  let P := C30RTod5OrdinaryNativeMeasuredClockCoefficients H J κ
  have mono {r d K r' d' K':ℝ} (rw:r'≤r) (dw:d'≤d) (kw:K≤K') (y:C) (Y:P r d K y) :
      P r' d' K' y := by
    obtain ⟨e,ey,price⟩:=Y
    refine ⟨e,ey,?_⟩
    intro a b g z Z same k
    obtain ⟨f,h₂,h₃,p,q,s,reg,pos,raw,slots,L,screen⟩:=
      price z ⟨Z.1,Z.2.trans_le rw⟩ same
    exact ⟨f,h₂,h₃,p,q,s,reg,pos,raw,fun i j=>(slots i j).trans kw,L.trans kw,
      fun v=>(mul_le_mul_of_nonneg_right dw (sq_nonneg ‖v‖)).trans (screen v)⟩
  have own (x:C) :
      ∃ r d K:ℝ,0<r ∧ 0<d ∧ 0≤K ∧
        ∃ U:Set C,IsOpen U ∧ x∈U ∧ ∀ y∈U,P r d K y := by
    let e:=chartAt (ℝ×ℝ) x
    let X:=fun z:ℝ×(ℝ×(ℝ×ℝ))=>J z.1 (z.2.1,e.symm z.2.2)
    obtain ⟨O,Oo,co,_,δ,δp,field,_,_⟩:=model.1 x
    obtain ⟨wAng,wAngp,_,w,wp,_,A,A₁,price⟩:=
      c30rTod5_the_one_original_normalized_periodic_gaussian_room_pays_all_its_clock_and_screen_coefficient_prices_on_one_smaller_genuine_disk
        H X κ p (orientedStationaryTime up p) δ O pp δp Oo (e x) co field
    let U := e.source∩e ⁻¹' Metric.ball (e x) wAng
    have Uo : IsOpen U := e.isOpen_inter_preimage Metric.isOpen_ball
    have xu : x∈U := ⟨mem_chart_source _ _,Metric.mem_ball_self wAngp⟩
    refine ⟨w,A⁻¹,A,wp,inv_pos.mpr (zero_lt_one.trans_le A₁),zero_le_one.trans A₁,U,Uo,xu,?_⟩
    intro y hy
    refine ⟨e,hy.1,?_⟩
    intro K Y g z hz B r
    have zb : (K z).2.2∈Metric.ball (e x) wAng := B.symm ▸ hy.2
    obtain ⟨rg,sp,ra,ro,ri,low⟩:=price z hz zb
    exact ⟨_,_,_,_,_,_,rg,sp,ra,ro,ri,low⟩
  obtain ⟨r,d,K,rp,dp,K₀,all⟩:=
    c30rTod5_a_single_late_physical_radius_and_spatial_lower_bound_fit_every_true_angular_chart P mono own
  exact ⟨r,d,max K 1,rp,dp,le_max_right _ _,fun y=>mono le_rfl le_rfl (le_max_left _ _) y (all y)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_normalized_counted_ordinary_writer_pays_all_its_same_angle_coefficients_with_one_common_native_coercive_price
