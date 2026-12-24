import C30RTod5TheExplicitExtremeModelInItsOriginalNativeFourAxesPaysItsExactCompensatedCylindricalMatrixR2
import C30RTod5TheFullFourColumnGramPriceOfOneBoundedPhysicalCoframeIsControlledByItsSameNativeMetricEntriesR3
import C30RSeatEndsTheTrueExtremeCorotatingEndHasAnAllTimeUniformLinearErrorWithAllNativeDerivativesOfItsPhysicalMetricAndFaradayFieldOnEveryFixedSpatialRatioAnnulusR2
import C30RTod5TheSameChargedGaussianAngleCompactlyPaysItsExactDensityClockModelAndSpatialCoframeWithoutSelectingNewFieldsR4

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap Metric C30RSeatEnds ClassificationInput WedgeEdge
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

private theorem c30rTod5_one_extreme_compensated_frame_has_bounded_literal_basis_columns
    (σ:ℝ)(sg:σ^2=1)(W:Ω)(C:ℝ)(cp:1≤C)(wb:‖W‖≤C):
    ∀i j:Ix4,|(c30rTod5OriginalExtremeCoframeLeg σ W (eAxis i)) j|≤C:=by
  have σ₁:|σ|=1:=by
    have h:(|σ|-1)*(|σ|+1)=0:=by nlinarith only [(sq_abs σ).trans sg]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by positivity))
  have w₀:|W.1|≤C:=(show |W.1|≤‖W‖ by rw [Prod.norm_def,←Real.norm_eq_abs];exact le_max_left _ _).trans wb
  have w₁:|W.2|≤C:=(show |W.2|≤‖W‖ by rw [Prod.norm_def,←Real.norm_eq_abs];exact le_max_right _ _).trans wb
  intro i j
  have f(w:E):c30rTod5OriginalExtremeCoframeLeg σ W w=
      WithLp.toLp 2 ![σ*w 0,w 1,w 2-σ*w 0*W.1,w 3-σ*w 0*W.2]:=by
    apply PiLp.ext
    intro k
    fin_cases k <;> rfl
  rw [f]
  fin_cases i <;> fin_cases j <;> simp [eAxis,abs_mul,σ₁,w₀,w₁,cp] <;> linarith only [cp,w₀,w₁,σ₁]

/-- On a compact subset of its own actual angular room, the
untampered original field of the normalized extreme end gives the
full uniform cylindrical Gram margin on its genuine physical
rescaling at unit ratio, with the original drift canceled in the
travel columns. The estimate is uniform over all scaled times. -/
theorem c30rTod5_the_genuine_original_extreme_unit_ratio_has_the_full_compensated_gram_error_of_its_own_native_charged_cylinder
    {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (R:OriginalC30RSignedDegreeSection H){P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    (c:edgeComponents R.sectionSet)[PreconnectedSpace ↥c.val][T2Space ↥c.val][CompactSpace ↥c.val][Nonempty ↥c.val][SecondCountableTopology ↥c.val]
    [MeasurableSpace ↥c.val][BorelSpace ↥c.val](up:Bool)
    (period:∃a>0,∀y∈c.val,P a y=y)
    (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
    (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0):
    letI:=ch
    let Q:=if up then H else H.horizonTimeReverse
    let j:=fun (r:ℝ)(z:ℝ×↥c.val)=>Q.actualExpBase (V z,r • N z)
    ∀A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i,
    (∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A) →
    ∀Γ:↥c.val→ℝ,ContMDiff PC RModel ∞ Γ → (∀x,0<Γ x) → ActualOriginalScreenSolenoidalDensity A Γ →
    OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ →
    ∀(W:(x:↥c.val)→TangentSpace PC x)(Φ:↥c.val×ℝ→↥c.val),
    (∀i y:↥c.val,y∈(chartAt Ω i).source → chartAt Ω i y∈Metric.ball (chartAt Ω i i) (A i).d →
      mfderiv PC PC (chartAt Ω i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Ω i).symm) (chartAt Ω i y)) →
    ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ → (∀x,Φ (x,0)=x) →
    (∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W) → (∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t)) →
    (∀s y,Γ (Φ (y,s))=Γ y) →
    (∀s x,∀v w:TangentSpace PC x,actualOriginalChargedTangentGram A (Φ (x,s))
      (mfderiv PC PC (fun z=>Φ (z,s)) x v) (mfderiv PC PC (fun z=>Φ (z,s)) x w)=actualOriginalChargedTangentGram A x v w) →
    (∃a>0,∀x,Φ (x,a)=x) → OriginalActualCorotatingChargedGaussianMetric A Γ Φ →
    ∀(i:↥c.val)(B:Set Ω),IsCompact B → B⊆Metric.ball (chartAt Ω i i) (A i).d →
    ∃η>0,∃C₀>0,∀ε∈Ioo (0:ℝ) η,∀σ:ℝ,σ^2=1 → ∀t:ℝ,∀θ∈B,
      let z:=c30rTod5CanonicalTravelSlots.symm (t,1,θ)
      let γ:=originalChargedAngularGram (A i).A (chargedGaussianAngleInjection θ)
      let Γ₀:=Γ ((chartAt Ω i).symm θ)
      let W₀:=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Ω i).symm) θ
      let g:=restMassActualNativeSpacetimeTensorPull (originalChargedScaledCorotatingEvent j i Γ Φ ε) H.g
      let V₀:=c30rTod5OriginalExtremeCoframeLeg σ W₀
      dist (fun a b:Ix4=>chartB g z (V₀ (eAxis a)) (V₀ (eAxis b)))
        (c30rTod5NormalizedOriginalExtremeCapFourMatrix Γ₀ γ)≤C₀*ε:=by
  classical
  letI:ChartedSpace Ω ↥c.val:=ch
  letI:IsManifold PC ∞ ↥c.val:=model.2.1
  intro Q j A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per static i B BC KB
  let B₀:=({(1:ℝ)}:Set ℝ)×ˢB
  have BD(y:Ω)(Y:y∈B):y∈(chartAt Ω i).target:=
    (A i).sub ((A i).ball (Metric.ball_subset_closedBall (KB Y)))
  have Bc:IsCompact B₀:=isCompact_singleton.prod BC
  have K₀:B₀⊆Ioi (0:ℝ)×ˢ(chartAt Ω i).target:=by
    intro z Z
    have z₀:z.1=1:=Z.1
    exact ⟨show 0<z.1 by rw [z₀]; exact zero_lt_one,BD z.2 Z.2⟩
  obtain ⟨η,ηp,price⟩:=
    both_true_fields_of_the_normalized_zero_gravity_material_end_have_a_uniform_linear_error_in_every_four_dimensional_native_jet_for_the_entire_time_line_on_every_finite_positive_ratio_annulus
      R c up period T tp D ch u V N model A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per i B₀ Bc K₀ false
  choose C Cpos Cprice using fun a b:Ix4=>price a b []
  let L₀:ℝ:=1+∑ a:Ix4,∑ b:Ix4,C a b
  have Lp:0<L₀:=lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (Finset.sum_nonneg fun a _=>Finset.sum_nonneg fun b _=>Cpos a b))
  have bound(a b:Ix4):C a b≤L₀:=
    ((Finset.single_le_sum (fun b _=>Cpos a b) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (fun a _=>Finset.sum_nonneg (fun b _=>Cpos a b)) (Finset.mem_univ a))).trans
      (le_add_of_nonneg_left zero_le_one)
  let Γc:=Γ∘(chartAt Ω i).symm
  let Wc:=chargedNativePhysicalDriftVector (A i).A Γc
  have gS(y:Ω)(hy:y∈B):ContDiffAt ℝ ∞ Γc y:=
    contMDiffAt_iff_contDiffAt.mp ((gs _).comp y ((contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt
      ((chartAt Ω i).open_target.mem_nhds (BD y hy))))
  have WC:ContinuousOn Wc B:=fun y hy=>
    ((the_actual_drift_norm_and_electric_read_of_one_charged_native_angular_cell_are_smooth_in_that_same_cell
      (A i) Γc y (gS y hy) (KB hy)).2.1).continuousAt.continuousWithinAt
  obtain ⟨A₀,wB⟩:=BC.exists_bound_of_continuousOn WC
  let U:=max 1 A₀
  have Up:1≤U:=le_max_left _ _
  have Upos:0<U:=zero_lt_one.trans_le Up
  refine ⟨η,ηp,16*L₀*U ^ 2,by positivity,?_⟩
  intro ε ep σ sg t θ θB z γ Γ₀ W₀ g V₀
  let h:=actualCorotatingLimitingMetric A Γ W Φ i
  have za:axisRead 1 z=1:=rfl
  have zb:chargedGaussianAngleProjection z=θ:=rfl
  have zB:(axisRead 1 z,chargedGaussianAngleProjection z)∈B₀:=by rw [za,zb];exact ⟨rfl,θB⟩
  have err(a b:Ix4):|g z a b-h z a b|≤L₀*ε:=by
    have bnd:=Cprice a b ε ep z zB
    change |g z a b-h z a b|≤C a b*ε at bnd
    exact bnd.trans (mul_le_mul_of_nonneg_right (bound a b) ep.1.le)
  have basis:∀a b:Ix4,h z a b=actualNHDegenerateStaticTimeModel γ Γ₀ 1 W₀
      (c30rTod5CanonicalTravelSlots (eAxis a)) (c30rTod5CanonicalTravelSlots (eAxis b)):=by
    intro a b
    have L:=the_common_metric_of_the_original_physical_normalized_zero_gravity_annulus_is_the_explicit_static_time_form_with_the_true_corotating_angular_velocity_in_each_original_launch_chart
      A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso static i z (by rw [za];exact zero_lt_one)
      (by rw [zb];exact KB θB) a b
    rw [za,zb] at L
    exact L
  have literal:=c30rTod5_the_same_physical_extreme_model_in_native_columns_is_its_exact_compensated_cylindrical_gram h z γ Γ₀ σ sg W₀ basis
  have WB:‖W₀‖≤U:=(wB θ θB).trans (le_max_right _ _)
  have frame:∀a b:Ix4,|V₀ (eAxis a) b|≤U:=
    c30rTod5_one_extreme_compensated_frame_has_bounded_literal_basis_columns σ sg W₀ U Up WB
  rw [←literal]
  have P₀:=c30rTod5_one_bounded_actual_four_column_frame_reads_the_full_uniform_gram_error_of_its_same_two_native_tensors
    g h z (fun a=>V₀ (eAxis a)) U (L₀*ε) (zero_le_one.trans Up) frame err
  exact P₀.trans_eq (by ring)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_genuine_original_extreme_unit_ratio_has_the_full_compensated_gram_error_of_its_own_native_charged_cylinder
