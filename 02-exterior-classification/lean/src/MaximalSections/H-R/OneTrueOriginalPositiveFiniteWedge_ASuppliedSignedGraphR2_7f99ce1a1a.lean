import C30RTod5OneMeasuredOriginalFiniteClosedRimHalfFromItsPhysicalCompactnessEntryDirectlySuppliesTheSameOldJacobiLapseThroughItsNativePositiveEvent
import C30RTod6AnActualPositiveHalfMaximalGraphAtEitherPhysicalEndpointAndInEitherOriginalNullRulerPaysItsOwnSignedBoundaryPressureAndWeakEquationWithoutAnySuppliedSeamNormalForm

import C30RTod5ARealFixedClockLiftOfTheSamePhysicalFiniteMetricRetainsItsWrittenSmoothSlotsWithoutOpeningTheSignedChamberR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric TopologicalSpace C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "A" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace C]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- On a single genuine original finite end, the measured positive
regular old section produces its own signed graph via the exact
physical wedge and its native coefficient chamber. The positive
events and the normalization of this old Jacobi book do not change.
Neither a separate reflected solution nor seam first derivatives
are part of the assumptions. -/
theorem c30rTod5_the_genuine_positive_finite_wedge_and_its_own_old_regular_graph_pay_one_true_local_native_Jacobi_trace_without_a_supplied_signed_section
    (N:RestActualOriginalPhysicalEndReceipt H τ)(one:N.a=1)
    {u:Q→ℝ}{k:OpenPartialHomeomorph Q V}
    (K:RestMassActualOneGraphNativeADMBook H τ N u k)(tag:K.hasNativeWindows)
    (e:OpenPartialHomeomorph Q (ℝ×C))(a:OpenPartialHomeomorph C A)
    (ζ:ℝ×C→C)(t:ℝ×C→ℝ)(κ B:ℝ)(y:C)(ya:y∈a.source)
    (X:E→M)(q:V→Q)(Q₀ H₀:ℝ→Cov2)(T:E→E)(U:Opens E)
    (μ ν:ℝ)(μp:0<μ)(νp:0<ν)
    (v:V→ℝ)(d kv m:ℝ)(dp:0<d)(kn:0≤kv)(kt:kv<1)(mp:0<m)(L:NNReal):
    letI:ChartedSpace V Q:=H.actualOrbitChartedSpace
    letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
    let S:=restMassActualOriginalGraphSection H τ N u
    let z:=c30rTod5ActualFiniteAngularFoot (a y)
    let R:=c30rTod6PhysicalNullRelabel μ ν
    let G:=fun s=>actualCoordinatePull R (Q₀ s)
    let j:=actualGraphTiltedRepackImmersion v
    let p:=actualGraphVerticalPhysicalSlope v
    let n:=fun x=>stationaryGraphNormalCoord (G 1) p (j x)
    let F:=fun p:ℝ×C=>(Real.exp (-p.1)*Real.cosh (t p))•endUnitAxis 0+c30rTod5ActualFiniteAngularFoot (a (ζ p))
    C30RTod6ClosedRegularWedge Q₀ H₀ μ ν (actualAxisRepack.symm (0,z)) U→
    c30rTod6NativeFullCoefficientChamber Q₀ (actualAxisRepack.symm (0,z)) U→
    (∀s∈Icc (0:ℝ) 1,actualGraphFaceMetricPull (Q₀ s)=Q₀ s)→
    ContDiffOn ℝ ∞ T (R ⁻¹' (U:Set E))→
    (∀z∈R ⁻¹' (U:Set E),T z 0=κ*z 1 ∧ T z 1=κ*z 0)→
    ContDiffOn ℝ ∞ v (ball z d∩actualGraphFaceHalf)→
    (∀x∈ball z d∩actualGraphFaceHalf,‖fderiv ℝ v x‖≤(L:ℝ) ∧
      m≤stationaryGraphPressure (G 1) p (j x) ∧ |v x|≤kv*x 0)→
    (∀x∈ball z d∩actualGraphFaceHalf,
      (∀w,chartB (G 1) (j x) (n x) (fderiv ℝ j x w)=0) ∧ actualGraphImmersionMaximalGauge (G 1) j n x=0)→
    ContMDiff CutModel RModel ∞ u→ContMDiff CutModel STModel ∞ S→
    (∀x∈ball z d,0<x 0→
      ContMDiffAt NativeSpaceTimeModel STModel ∞ X (j x) ∧ X (j x)=S (q x) ∧
      G 1 (j x)=restMassActualNativeSpacetimeTensorPull X H.g (j x)∧
      mfderiv NativeSpaceTimeModel STModel X (j x) (T (j x))=H.T (X (j x)))→
    (∀p∈e.target,ζ p∈a.source→|t p|≤B)→
    (∀p∈e.target,ζ p∈a.source→F p∈ball z d→q (F p)=e.symm p)→
    ∀ε>0,∃O:Set C,IsOpen O ∧ y∈O ∧ ∃ρ>0,∀p∈e.target,
      ζ p∈O→Real.exp (-p.1)<ρ→|K.N (e.symm p)|<ε:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro S z R G j p n F wedge native reflect TS Tl vS measured equation us ss written bound read
  have z0:z 0=0:=by simp [z,c30rTod5ActualFiniteAngularFoot,endUnitAxis]
  obtain ⟨W,_,same,b,bp,bd,r,rp,rb,m₀,m₀p,halfFields⟩:=
    c30rTod6_the_lorentz_and_true_jet_rooms_of_the_same_physical_wedge_pay_the_actual_reflected_limit_its_entire_half_graph_directly_from_its_measured_positive_maximal_geometry
      Q₀ H₀ U z z0 μ ν μp νp wedge native reflect d kv m dp kn kt mp L
  have sub:(ball z b∩actualGraphFaceHalf)⊆ball z d∩actualGraphFaceHalf:=
    inter_subset_inter (ball_subset_ball bd.le) Subset.rfl
  obtain ⟨half,oneS,sameHeight,zero⟩:=halfFields 1 (by constructor <;> norm_num) v
    (vS.mono sub) (fun x hx=>measured x (sub hx)) (fun x hx=>equation x (sub hx))
  obtain ⟨domain,joint,room⟩:=same
  have rbd:r≤d:=(lt_trans rb bd).le
  have rs:(ball z r∩actualGraphFaceHalf)⊆ball z b∩actualGraphFaceHalf:=
    inter_subset_inter (ball_subset_ball rb.le) Subset.rfl
  have hc:c30rTod6ClosedPhysicalClock (Real.pi/2)=1:=by
    simp [c30rTod6ClosedPhysicalClock,Real.sin_pi_div_two]
  have gs₁:∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G 1 z i j) W:=
    c30rTod5_the_actual_closed_parameter_clock_keeps_the_same_signed_spacetime_smoothness_on_its_fixed_physical_fiber
      G W (Real.pi/2) 1 hc joint
  have sc(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>G half.s z i j) W:=by
    rw [oneS]
    exact gs₁ i j
  have data:=room 1 (by constructor <;> norm_num)
  have gd(z:E)(hz:z∈W):(G half.s z).det<0:=by rw [oneS];exact (data.2 z hz).1
  have sy(z:E)(hz:z∈W):(G half.s z).transpose=G half.s z:=by rw [oneS];exact (data.2 z hz).2.2.2.1
  have lr(z:E)(hz:z∈W):∃L:E≃L[ℝ]E,∀a b,actualFillingPair4 (G half.s z) a b=graphMinkowskiPair (L a) (L b):=by
    rw [oneS];exact (data.2 z hz).2.2.2.2.1
  refine c30rTod5_the_same_measured_physical_finite_half_needs_only_its_actual_old_positive_events_to_pay_the_local_native_Jacobi_lapse
    N one K tag e a ζ t κ B y ya X q G T W W.isOpen r m₀ (max (L:ℝ) kv) rp m₀p L half v
    sc gd sy lr (TS.mono domain) (fun z hz=>Tl z (domain hz)) (sameHeight.mono rs) us ss ?_ bound ?_
  · intro x hx xp
    rw [oneS]
    exact written x (ball_subset_ball rbd hx) xp
  · intro p hp hy h
    exact read p hp hy (ball_subset_ball rbd h)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_genuine_positive_finite_wedge_and_its_own_old_regular_graph_pay_one_true_local_native_Jacobi_trace_without_a_supplied_signed_section
