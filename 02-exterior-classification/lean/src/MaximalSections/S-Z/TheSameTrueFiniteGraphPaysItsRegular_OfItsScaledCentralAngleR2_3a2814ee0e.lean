import C30RTod5TheActualMapBetweenTheSameFiniteScaledAndRegularWritersOwnsItsIsometryAndRegularClockDerivativeR2
import C30RTod5TheSameActualRegularAndNormalizedFiniteWritersCarryEveryOneOfTheirOriginalGraphTangentLegs
import C30RTod5TheMeasuredScaledAngleOfTheSameFiniteGraphPaysItsFullRegularPressureAndGradientWithoutASecondObserverR2

namespace EMClassification.Tod4
open Filter Set Function Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

/-- On the original graph, measured at its true physical radius,
the central comparison angle gives both complete regular first jets
and a strict pressure for that same regular graph. The isometry,
clock derivative and onto map of the three tangent legs are supplied
by the actual physical rechart, not extra geometric estimates. -/
theorem c30rTod5_the_actual_old_finite_central_angle_of_the_same_true_roof_pays_every_regular_first_column_and_positive_pressure
    (G B:Cov2)(h w:V→ℝ)(x q:V)(n:E)(κ ε L m M A b:ℝ)(y:ℝ×ℝ)
    (kp:0<κ)(ep:0<ε)(mp:0<m)(Ap:0≤A)(bp:0<b)
    (cx:x 0=1)(cy:x 1=0)(cz:x 2=0)(hL:|h x|≤L)
    (hs:DifferentiableAt ℝ h x)(ws:DifferentiableAt ℝ w q):
    let F:=c30rTod5ActualRegularPositiveFiniteZoom κ ε y
    let js:=actualGraphTiltedRepackImmersion h
    let jr:=actualGraphTiltedRepackImmersion w
    let z:=js x
    let p:=jr q
    let f:=fun a:V=>(actualAxisRepack (F (js a))).2
    let D:=ε⁻¹ • fderiv ℝ F z
    let c:=(2*Real.exp (κ*L)/κ)/Real.sqrt m
    let C:=Real.sqrt (A+c^2)
    F z=p → (F∘js)=ᶠ[𝓝 x](jr∘f) →
    (∀a d,chartB G z a d=chartB B (F z) (D a) (D d)) →
    IsUnit (G z).det→IsUnit (B p).det→(G z).transpose=G z→(B p).transpose=B p→
    (∃J:E≃L[ℝ]E,∀a d,chartB G z a d=graphMinkowskiPair (J a) (J d)) →
    m≤graphActualClockSquare G (axisRead 0) z→chartB G z n n= -1→
    chartB G z (eAxis 0) (eAxis 0)<0→chartB G z n (eAxis 0)<0→
    -chartB G z n (graphActualTemporalObserver G (axisRead 0) z)≤M→
    (∀a,chartB G z n (fderiv ℝ js x a)=0) →
    b^2≤ -B p 0 0→(∀i:Ix4,|B p i i|≤A)→
    (∀i:Ix3,|(actualGraphFullJetDisplay w q).2.2 i|≤ M*(C+c)/b) ∧
    ‖(actualGraphFullJetDisplay w q).2.2‖≤3*(M*(C+c)/b) ∧
    (2*M*c)⁻¹^2≤stationaryGraphPressure B (actualGraphVerticalPhysicalSlope w) p:=by
  intro F js jr z p f D c C pos same metric gD bD gSym bSym fr gp nn timelike fut angle ort vb db
  obtain ⟨a0,aspace⟩:=c30rLead14_actualAxisRepack_symm_reads_all_slots (h x,x)
  have z0:axisRead 0 z=h x:=a0
  have z1:axisRead 1 z=1:=(aspace 0).trans cx
  have z2:axisRead 2 z=0:=(aspace 1).trans cy
  have z3:axisRead 3 z=0:=(aspace 2).trans cz
  have r:0<axisRead 1 z:=by rw [z1];norm_num
  obtain ⟨I,_,DF,bpair,clock⟩:=
    c30rTod5_the_same_true_regular_finite_ambient_map_gives_its_own_physical_isometry_and_covector_reading
      G B κ ε kp ep y z r fr metric
  have point:p=c30rTod5CanonicalTravelSlots.symm (c30rTod5NativeFiniteRindlerPoint ε (κ*h x) y):=by
    rw [←pos]
    change c30rTod5CanonicalTravelSlots.symm (c30rTod5NativeFiniteRindlerPoint
      (ε*axisRead 1 z) (κ*axisRead 0 z) (y.1+ε*axisRead 2 z,y.2+ε*axisRead 3 z))=_
    simp only [z0,z1,z2,z3,mul_one,mul_zero,add_zero,Prod.eta]
  have leg:=c30rTod5_the_same_physical_finite_regraph_maps_onto_all_its_original_regular_tangent_legs
    h w F q x I ε ep hs ws pos DF same
  change (∀a d,chartB G z a d=chartB B (F z) (I a) (I d)) at bpair
  change (∀a,fderiv ℝ (c30rTod5ActualRegularFiniteTime κ) (F z) (I a)=ε⁻¹*fderiv ℝ (axisRead 0) z a) at clock
  rw [pos] at bpair clock
  exact c30rTod5_the_same_positive_finite_graph_keeps_its_measured_comparison_angle_and_controls_all_true_regular_columns_and_pressure
    G B h w x q n I κ ε (h x) L m M A b kp ep mp Ap bp hL y ws point
    gD bD gSym bSym fr bpair clock gp nn timelike fut angle ort leg vb db

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_old_finite_central_angle_of_the_same_true_roof_pays_every_regular_first_column_and_positive_pressure
