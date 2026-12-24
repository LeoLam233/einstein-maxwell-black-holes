import C30RTod5TheActualChargedBookWritesTheSameSmoothEllipticRowsAndIntrinsicMassCurrentThroughoutEveryNativeAngleR4
import C30RTod5TheStrictlyLocalConvexDriftErrorHasOneTrueZeroMeanRepresentativeAndItsTwoSidedPhysicalTestPriceR3
import C30RTod5TheActualSmoothChargedAngularWeakTestsGiveTheLiteralOriginalSolenoidalEquationAtEveryPhysicalRoomPointR2
import C30RTod5TheSameChargedMeasuredAtlasPaysEveryTrueCompactAdjointTestThroughItsOwnLowOrderPhysicalCurrentR4
import C30RTod5OnePhysicalMeasuredAngularAtlasMakesItsFiniteActualL2PartitionAndBothNativeMapsInTheSameSquaresR2

namespace EMClassification.Tod4
open C30RSeatEnds WedgeEdge ClassificationInput Tod3.Recovery Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E₂" => LabelPlane
local notation "D" => SpaceTimeModel
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₁" => 𝓘(ℝ,ℝ)

variable {M S:Type*} [TopologicalSpace M][ChartedSpace D M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {Y:Type*} [TopologicalSpace Y][T2Space Y][CompactSpace Y][Nonempty Y][SecondCountableTopology Y]
 [MeasurableSpace Y][BorelSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]
local notation "E₀" => (c30rTod5ActualSmoothAngularTrialFunctions (Y:=Y))

theorem c30rTod5_the_true_physical_solenoidal_equation_has_its_same_classical_divergence_on_every_registered_angular_chart
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×Y→M}(A:(i:Y)→OriginalNativeChargedHorizonRoom H j i)
    (B:C30RTod5ActualChargedMeasuredTrialBook A)
    (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i))
    (u:Y→ℝ)(us:ContMDiff I₂ I₁ ∞ u)(pde:ActualOriginalScreenSolenoidalDensity A u)
    (i:Y)(z:E₂)(Z:z∈(B.B.chart i).target):
    c30rTod5ActualAngularNativeDivergenceOperator (c30rTod5NativeAngularWeightedPrincipal (A i).A)
      (c30rTod5NativeAngularWeightedLower (A i).A) (u∘(B.B.chart i).symm) z=0 := by
  let e:=B.B.chart i
  let F:=c30rTod5WriteSameProductAngle
  let K:=c30rTod5ReadSameProductAngle
  let g:=u∘e.symm
  let y:=K z
  have yz:F y=z:=c30rTod5_write_read_same_product_angle z
  have hr:y∈Metric.ball (chartAt Ω i i) (A i).d:=(B.target i z).1 Z
  have ug:u∘(chartAt Ω i).symm=g∘F:=by
    funext t
    have iR(w:E₂):e.symm w=(chartAt Ω i).symm (K w):=by
      change (B.B.chart i).symm w=_
      rw [B.chart i]
      rfl
    change u ((chartAt Ω i).symm t)=u (e.symm (F t))
    rw [iR,c30rTod5_read_write_same_product_angle]
  have gS:ContDiffOn ℝ ∞ g e.target:=by
    intro w W
    exact (contMDiffAt_iff_contDiffAt.mp ((us _).comp w
      ((B.inverse i).contMDiffAt (e.open_target.mem_nhds W)))).contDiffWithinAt
  obtain ⟨_,as,bs,_,_⟩:=c30rTod5_the_actual_original_screen_rows_are_positive_and_smooth_on_the_whole_registered_chart A B owns i
  have q:=c30rTod5_the_literal_native_weighted_angular_divergence_is_the_original_gaussian_mass_divergence
    (A i).A e.target e.open_target g _ _ as bs (fun _ _ _ _=>rfl) (fun _ _ _=>rfl) gS y (yz.symm ▸ Z)
  have hz:=pde i y hr
  rw [ug] at hz
  rw [yz] at q
  exact q.symm.trans hz

/-- Absolute value is not treated as smooth at its zeros. Its actual
continuous function first satisfies all original weak angular tests, by
convex regularization, same compact area and the true adjoint identity. -/
theorem c30rTod5_the_absolute_value_of_one_same_charged_angular_density_satisfies_every_literal_original_weak_test
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×Y→M}(A:(i:Y)→OriginalNativeChargedHorizonRoom H j i)
    (B:C30RTod5ActualChargedMeasuredTrialBook A)
    (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i))
    (u:Y→ℝ)(us:ContMDiff I₂ I₁ ∞ u)(pde:ActualOriginalScreenSolenoidalDensity A u)
    (i:Y)(z:E₂)(Z:z∈(B.B.chart i).target)(R:C30RTod5ActualChargedAdjointRoom A B i z)
    (p:E₂→ℝ)(ps:ContDiff ℝ ∞ p)(pk:HasCompactSupport p)(pt:tsupport p⊆R.O):
      (∫x,|u x| *(c30rTod5ActualCompactAngularAreaTest B.B i
        (c30rTod5EuclideanAngularWeakOperator R.a R.b p)) x ∂B.μ)=0 := by
  classical
  let μ:=B.μ
  letI:IsFiniteMeasure μ:=B.finite
  let e:=B.B.chart
  let δ(i:Y)(w:E₂)(W:w∈(e i).target):0<B.B.realDensity i w:=(B.density i w W).2
  obtain ⟨N,S,χ,loc,cut,one,_,_,_⟩:=
    c30rTod5_the_actual_measured_angle_family_has_a_finite_native_square_partition_with_its_own_original_L2_reconstruction
      B.B μ B.area δ B.forward B.inverse
  let I:=↥N
  let label(k:I):=k.val
  let a(k:I):=c30rTod5NativeAngularWeightedPrincipal (A (label k)).A
  let b(k:I):=c30rTod5NativeAngularWeightedLower (A (label k)).A
  let X(ε:ℝ)(ep:0<ε):E₀:=
    ⟨⟨c30rTod5AngularAbsRegularization ε∘u,
      (c30rTod5_the_positive_angular_absolute_regularizer_is_smooth_for_every_positive_epsilon ε ep).continuous.comp us.continuous⟩,
      ((c30rTod5_the_positive_angular_absolute_regularizer_is_smooth_for_every_positive_epsilon ε ep).contMDiff).comp us⟩
  have rows(k:I):=c30rTod5_the_actual_original_screen_rows_are_positive_and_smooth_on_the_whole_registered_chart A B owns (label k)
  have pde'(k:I)(w:E₂)(W:w∈(e (label k)).target):=
    c30rTod5_the_true_physical_solenoidal_equation_has_its_same_classical_divergence_on_every_registered_angular_chart
      A B owns u us pde (label k) w W
  obtain ⟨C,Cp,price⟩:=
    c30rTod5_the_same_regularized_angular_current_has_a_two_sided_weak_error_with_one_true_compact_area
      B.B μ B.area B.forward B.inverse δ B.B.densityContinuous label χ
      (fun k=>(cut k).1) (fun k=>((S k).source ▸ (cut k).2.2.1)) (fun k x=>((cut k).2.2.2.2 x).1) one
      a b (fun k=>(rows k).2.1) (fun k=>(rows k).2.2.1) (fun k=>(rows k).2.2.2.2) u us pde'
      (fun ε ep=>B.current (X ε ep))
      (fun ε ep v vs=>(c30rTod5_one_intrinsic_first_order_angular_drift_has_the_same_continuous_actual_test_pairing_in_every_native_room
        A (X ε ep).val v (X ε ep).property vs _ (B.currentRead (X ε ep))).1)
      (fun ε ep k=>(c30rTod5_the_differential_of_the_measured_charged_chart_writes_its_actual_intrinsic_current_as_the_same_weighted_rows
        A B owns (label k) (X ε ep)).2)
  let v:=c30rTod5ActualGlobalCompactAngularTest (e i) p
  have vS:ContMDiff I₂ I₁ ∞ v:=
    (c30rTod5_the_same_compact_written_angular_test_is_one_global_smooth_trial_with_its_literal_physical_support
      (e i) (B.forward i) p ps pk (pt.trans R.actual)).1
  obtain ⟨K,Kb⟩:=(isCompact_univ (X:=Y)).exists_bound_of_continuousOn vS.continuous.continuousOn
  let K₀:=max 0 K
  have Kp:0≤K₀:=le_max_left _ _
  have vb(x:Y):|v x|≤K₀:=((by simpa only [Real.norm_eq_abs] using Kb x (mem_univ x) : |v x|≤K)).trans (le_max_right _ _)
  let D₁:=c30rTod5EuclideanAngularWeakOperator R.a R.b p
  let q:=c30rTod5ActualCompactAngularAreaTest B.B i D₁
  have sD:=c30rTod5_the_whole_adjoint_angular_test_is_smooth_and_has_no_support_beyond_its_true_compact_test R.a R.b R.aS R.bS p ps
  have qc:Continuous q:=(c30rTod5_the_actual_compact_chart_test_is_a_continuous_linear_form_on_the_original_angular_area_L2
    B.B i μ (δ i) D₁ sD.1.continuous (pk.of_isClosed_subset isClosed_closure sD.2) (sD.2.trans (pt.trans R.actual))).1
  let L:=K₀*(μ.real univ*(2*C))
  have Lp:0≤L:=by dsimp only [L];positivity
  refine c30rTod5_the_two_sided_conservation_price_pays_exact_weak_solubility_of_the_true_angular_absolute_value μ u q L Lp
    (qc.integrable_of_hasCompactSupport isClosed_closure.isCompact)
    ((us.continuous.abs.mul qc).integrable_of_hasCompactSupport isClosed_closure.isCompact)
    (fun ε E=>(((X ε E.1).property.continuous).mul qc).integrable_of_hasCompactSupport isClosed_closure.isCompact) ?_
  intro ε E
  let w:=X ε E.1
  have vs:ContDiffOn ℝ ∞ (w.val∘(e i).symm) (e i).target:=by
    intro t T
    exact (contMDiffAt_iff_contDiffAt.mp ((w.property _).comp t
      ((B.inverse i).contMDiffAt ((e i).open_target.mem_nhds T)))).contDiffWithinAt
  obtain ⟨g,gs,gr⟩:=R.extend _ vs
  have pair:=c30rTod5_a_local_compact_adjoint_test_of_the_same_original_charged_measure_is_exactly_the_negative_intrinsic_first_order_pair
    A B i R.O R.O.isOpen R.actual R.a R.b R.aS R.bS R.aRead R.bRead p ps pk pt w g gs gr
  change (∫x,c30rTod5AngularAbsRegularization ε (u x)*q x ∂μ)=
    -(∫x,(show ℝ from mfderiv I₂ I₁ v x (B.current w x)) ∂μ) at pair
  rw [pair,abs_neg]
  exact price ε E.1 v vS K₀ Kp vb

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_physical_solenoidal_equation_has_its_same_classical_divergence_on_every_registered_angular_chart
#print axioms EMClassification.Tod4.c30rTod5_the_absolute_value_of_one_same_charged_angular_density_satisfies_every_literal_original_weak_test