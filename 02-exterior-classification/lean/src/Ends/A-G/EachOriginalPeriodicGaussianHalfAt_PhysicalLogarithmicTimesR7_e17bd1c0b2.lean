import C30RSeatEndsAllTheTrueSignedGaussianSourcePointsIncludingTheOldHorizonReadTheSameOriginalEinsteinMaxwellEquationsInTheirPhysicalWrittenCoordinatesR2
import C30RSeatEndsTheOriginalMixedComponentWithARealReturnOwnsOnEachLogarithmicHalfOneOpenPeriodicElectrovacuumGaussianSourceWithItsActualNonaffinityAndMaterialZeroTimeReferenceR4
import TOD6_OTHER_END_ACTUAL_C30R_THE_SAME_FOUR_ORIGINAL_GAUSSIAN_NULL_COORDINATES_READ_THE_SIGNED_TRANSVERSE_EXPONENTIAL_RADIUS_AND_BOTH_HORIZON_LABELS_ON_A_RADIALLY_CONVEX_OPEN_ROOM_R2
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- The tensor source is the signed Gaussian exponential written in the
original angular chart, in precisely the coordinates (v,r,x¹,x²) used
by the radial Einstein–Maxwell recurrence. No material event at the
missing bifurcation origin is supplied or constructed. -/
def PhysicalPeriodicEinsteinMaxwellGaussianTube
    (H:ClassificationInput (M:=M) (S:=S))(X:(ℝ×(ℝ×(ℝ×ℝ)))→M)(T s η:ℝ)(O:Set (ℝ×ℝ)):Prop:=
  let K:=actualSingleNullCollarRead;let Y:=X∘K
  let W:=K ⁻¹' (Ioo (-η) η×ˢ ((univ:Set ℝ)×ˢO))
  let g:=restMassActualNativeSpacetimeTensorPull Y H.g;let F:=restMassActualNativeSpacetimeTensorPull Y H.F
  IsOpen W ∧ (∀z∈W,MapsTo (gncActualRadialSegment z) (Icc (0:ℝ) 1) W) ∧
    (∀z∈W,∀t:ℝ,z+t • eAxis 0∈W) ∧
    (∀z∈W,PhysicalRegularAt Y z ∧ Y (z+T • eAxis 0)=H.flow.eval s (Y z)) ∧
    (∀i j,ContDiffOn ℝ ∞ (fun z=>g z i j) W) ∧ (∀i j,ContDiffOn ℝ ∞ (fun z=>F z i j) W) ∧
    (∀z,(g z).transpose=g z) ∧ (∀z,(F z).transpose= -F z) ∧
    (∀z∈W,(g z).det<0 ∧ EinsteinMaxwellAt g F z) ∧
    ∀z∈W,g (z+T • eAxis 0)=g z ∧ F (z+T • eAxis 0)=F z

theorem the_same_open_periodic_physical_Gaussian_room_has_the_whole_original_electrovac_PDE_at_its_axis_and_on_the_signed_sides_at_every_logarithmic_time
    (H:ClassificationInput (M:=M) (S:=S))(X:(ℝ×(ℝ×(ℝ×ℝ)))→M)(T s η:ℝ)(ep:0<η)
    (O:Set (ℝ×ℝ))(op:IsOpen O)
    (real:∀r∈Ioo (-η) η,∀b∈O,∀t:ℝ,
      PhysicalRegularAt X (r,t,b) ∧ X (r,t+T,b)=H.flow.eval s (X (r,t,b)) ∧
      ∀u v:ℝ×(ℝ×(ℝ×ℝ)),PhysicalPullbackAt H.g X (r,t+T,b) u v=PhysicalPullbackAt H.g X (r,t,b) u v ∧
          PhysicalPullbackAt H.F X (r,t+T,b) u v=PhysicalPullbackAt H.F X (r,t,b) u v):
    PhysicalPeriodicEinsteinMaxwellGaussianTube H X T s η O:=by
  unfold PhysicalPeriodicEinsteinMaxwellGaussianTube
  let E:=ℝ×(ℝ×(ℝ×ℝ))
  intro K Y W g F
  obtain ⟨axes,_,wo,rad⟩:=the_native_reading_of_velocity_radius_and_both_generator_labels_gives_a_genuine_radially_convex_open_room_for_the_same_gaussian_null_chart η ep (univ×ˢO) (isOpen_univ.prod op)
  have ko:K (eAxis 0)=((0:ℝ),(1:ℝ),(0:ℝ),(0:ℝ)):=by simpa using axes (0:Ix4)
  have shift(z:SpaceTimeModel)(t:ℝ):K (z+t • eAxis 0)=((K z).1,(K z).2.1+t,(K z).2.2):=by
    rw [map_add,map_smul,ko]
    ext <;> simp [smul_eq_mul]
  have time(z)(hz:z∈W)(t:ℝ):z+t • eAxis 0∈W:=by
    change (K (z+t • eAxis 0)).1∈Ioo (-η) η ∧ (K (z+t • eAxis 0)).2.1∈univ ∧ (K (z+t • eAxis 0)).2.2∈O
    rw [shift];exact ⟨hz.1,mem_univ _,hz.2.2⟩
  have ki:Injective K:=by
    intro x y hh
    ext i
    fin_cases i
    · exact congrArg (fun z:E=>z.2.1) hh
    · exact congrArg (fun z:E=>z.1) hh
    · exact congrArg (fun z:E=>z.2.2.1) hh
    · exact congrArg (fun z:E=>z.2.2.2) hh
  have km:ContMDiff NativeSpaceTimeModel 𝓘(ℝ,E) ∞ K:=contMDiff_iff_contDiff.mpr K.contDiff
  have xreg(z)(hz:z∈W):PhysicalRegularAt X (K z):=(real _ hz.1 _ hz.2.2 _).1
  have deriv(z)(hz:z∈W):mfderiv NativeSpaceTimeModel STModel Y z=(mfderiv 𝓘(ℝ,E) STModel X (K z)).comp K:=by
    have kD:mfderiv NativeSpaceTimeModel 𝓘(ℝ,E) K z=K:=by rw [mfderiv_eq_fderiv];exact K.fderiv
    exact (mfderiv_comp z ((xreg z hz).1.mdifferentiableAt (by decide)) (km.mdifferentiable (by decide) z)).trans (by rw [kD];rfl)
  have reg(z)(hz:z∈W):PhysicalRegularAt Y z:=by
    refine ⟨(xreg z hz).1.comp z (km z),?_⟩
    rw [deriv z hz];exact (xreg z hz).2.comp ki
  have coeff(B:MetricField M)(z)(hz:z∈W)(i j:Ix4):
      restMassActualNativeSpacetimeTensorPull Y B z i j=PhysicalPullbackAt B X (K z) (K (eAxis i)) (K (eAxis j)):=by
    unfold restMassActualNativeSpacetimeTensorPull PhysicalPullbackAt
    change B (Y z) (mfderiv NativeSpaceTimeModel STModel Y z (eAxis i)) (mfderiv NativeSpaceTimeModel STModel Y z (eAxis j))=_
    rw [deriv z hz];rfl
  obtain ⟨gc,fc,symm,skew,eq⟩:=every_actual_signed_four_dimensional_immersion_into_the_original_solution_reads_the_true_Einstein_Maxwell_equations_and_the_Lorentz_determinant_on_its_whole_open_source H Y W wo reg
  refine ⟨wo,rad,time,?_,gc,fc,symm,skew,eq,?_⟩
  · intro z hz
    refine ⟨reg z hz,?_⟩
    change X (K (z+T • eAxis 0))=H.flow.eval s (X (K z))
    rw [shift];exact (real _ hz.1 _ hz.2.2 _).2.1
  · intro z hz
    have point:=real (K z).1 hz.1 (K z).2.2 hz.2.2 (K z).2.1
    constructor
    · ext i j;change restMassActualNativeSpacetimeTensorPull Y H.g (z+T • eAxis 0) i j=restMassActualNativeSpacetimeTensorPull Y H.g z i j
      rw [coeff H.g _ (time z hz T),coeff H.g z hz,shift];exact (point.2.2 _ _).1
    · ext i j;change restMassActualNativeSpacetimeTensorPull Y H.F (z+T • eAxis 0) i j=restMassActualNativeSpacetimeTensorPull Y H.F z i j
      rw [coeff H.F _ (time z hz T),coeff H.F z hz,shift];exact (point.2.2 _ _).2

def actualOriginalMixedPeriodicArmWithPhysicalWrittenElectrovacSource
    {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (R:OriginalC30RSignedDegreeSection H)
    (k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(up:Bool)(C:Set (edgeOf R.sectionSet))(T a:ℝ):Prop:=
    let Q:=if up then H else H.horizonTimeReverse
    ∃ch:ChartedSpace (ℝ×ℝ) C,letI:=ch
    ∃man:IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C,letI:=man
    ∃(W:(p:M)→TVec p)(B:ℝ→C→ℝ×ℝ)(w:C→ℝ),
      let L:=fun y:C=>(y.val.val.point,horizonObserverNormalize (Q.g y.val.val.point) (k y.val).2.2 (W y.val.val.point))
      let κ:=Real.log a/T;let A:=fun y:C=>(B T y).1/(a-1)
      let V:=fun u:ℝ×C=>(H.originalCenteredAffinePhase (L u.2) (Real.exp (κ*u.1-w u.2)-A u.2)).1
      ∃N:(v:ℝ×C)→TVec (V v),let J:=fun (r:ℝ)(v:ℝ×C)=>Q.actualExpBase (V v,r • N v)
        (∀t y,ActualRegularLogGaussianPrice H V J κ t y) ∧
        ∀y:C,let e:=chartAt (ℝ×ℝ) y;let X:=fun z:ℝ×(ℝ×(ℝ×ℝ))=>J z.1 (z.2.1,e.symm z.2.2)
          ∃O:Set (ℝ×ℝ),IsOpen O ∧ e y∈O ∧ O⊆e.target ∧ ∃η>0,PhysicalPeriodicEinsteinMaxwellGaussianTube H X T (orientedStationaryTime up T) η O ∧
          ∀r∈Ioo (0:ℝ) η,∀b∈O,∀t:ℝ,X (r,t,b)∈H.outside

/-- Use the W, B, w, ordinary material ray and transverse phase selected
by this ORIGINAL component. They are not chosen a second time to make
some coordinate PDE hold. -/
theorem every_angle_of_the_actual_periodic_missing_arm_of_the_original_degree_one_section_owns_its_real_entire_periodic_electrovac_source
    {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    {R:OriginalC30RSignedDegreeSection H}{P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}{up:Bool}{C:Set (edgeOf R.sectionSet)}
    {inv:∀s y,y∈C→P s y∈C}{T a:ℝ}
    (arm:OriginalMixedArmOwnsItsActualGaussianHalf R P k up C inv T a):
    actualOriginalMixedPeriodicArmWithPhysicalWrittenElectrovacSource R k up C T a:=by
  unfold actualOriginalMixedPeriodicArmWithPhysicalWrittenElectrovacSource
  intro Q
  obtain ⟨ch,man,W,B,w,_,_,_,_,_,_,_,_,_,N,_,_,rooms,_,_,actual⟩:=arm
  letI natCh:ChartedSpace (ℝ×ℝ) C:=ch
  letI natMan:IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C:=man
  refine ⟨ch,man,W,B,w,N,rooms,?_⟩
  intro y e X
  obtain ⟨O,op,oy,sub,η,ep,phys,enter⟩:=actual y
  exact ⟨O,op,oy,sub,η,ep,the_same_open_periodic_physical_Gaussian_room_has_the_whole_original_electrovac_PDE_at_its_axis_and_on_the_signed_sides_at_every_logarithmic_time H X T _ η ep O op phys,enter⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_open_periodic_physical_Gaussian_room_has_the_whole_original_electrovac_PDE_at_its_axis_and_on_the_signed_sides_at_every_logarithmic_time
#print axioms EMClassification.C30RSeatEnds.every_angle_of_the_actual_periodic_missing_arm_of_the_original_degree_one_section_owns_its_real_entire_periodic_electrovac_source
