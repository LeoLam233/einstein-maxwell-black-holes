import C30RSeatEndsTheActualMetricAndFaradayFormOfTheSameCountedZeroGravityEndConvergeWithLinearErrorInEveryNativeJetOnEveryCompactAnnulusOfItsTrueNormalizedCorotatingChartR3
import C30RSeatEndsEveryTrueNormalizedChargedSpacetimeAnnulusHasAnActualScaledTimePeriodForBothOriginalTensorsComingFromThePeriodicPhysicalAngularLabelsOfThisCountedEndR3
import C30RSeatEndsTheActualRescaledAnnulusSharesItsCompactSlabJetRatesWithEveryTrueTimeOnTheSameSpatialAnnulusBecauseThePhysicalPeriodShrinksToZeroR2
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]


private theorem genuineCorotatingFiniteClockReconstruction (z:E):
 originalChargedNativePhaseVector (axisRead 0 z,axisRead 1 z,chargedGaussianAngleProjection z)=z:=by
 ext i;fin_cases i <;>simp [originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
private theorem actualPhysicalCorotatingCompactFundamentalClockSlice (T:ℝ)(K:Set (ℝ×Ω))(kc:IsCompact K):
 IsCompact {z∈{q:E|(axisRead 1 q,chargedGaussianAngleProjection q)∈K}|axisRead 0 z∈Icc (0:ℝ) T}:=by
 let F:=originalChargedNativePhaseVector
 have fc:Continuous F:=by unfold F originalChargedNativePhaseVector;fun_prop
 have eq:F '' (Icc (0:ℝ) T×ˢK)={z∈{q:E|(axisRead 1 q,chargedGaussianAngleProjection q)∈K}|axisRead 0 z∈Icc (0:ℝ) T}:=by
  ext z;constructor
  · rintro ⟨p,⟨ht,hk⟩,rfl⟩
    have r:axisRead 1 (F p)=p.2.1:=by simp [F,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
    have t:axisRead 0 (F p)=p.1:=by simp [F,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
    have y:chargedGaussianAngleProjection (F p)=p.2.2:=by ext <;>simp [F,originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
    exact ⟨by change (axisRead 1 (F p),chargedGaussianAngleProjection (F p))∈K;rw [r,y];exact hk, t.symm ▸ ht⟩
  · rintro ⟨hz,ht⟩
    exact ⟨(axisRead 0 z,axisRead 1 z,chargedGaussianAngleProjection z),⟨ht,hz⟩,genuineCorotatingFiniteClockReconstruction z⟩
 rw [←eq];exact (isCompact_Icc.prod kc).image fc

theorem both_true_fields_of_the_normalized_zero_gravity_material_end_have_a_uniform_linear_error_in_every_four_dimensional_native_jet_for_the_entire_time_line_on_every_finite_positive_ratio_annulus
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 (R:OriginalC30RSignedDegreeSection H){P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (period:∃a>0,∀y∈c.val,P a y=y)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let j:=fun (r:ℝ)(z:ℝ×↥c.val)=>Q.actualExpBase (V z,r • N z)
 ∀A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i,
 (∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)→
 ∀Γ:↥c.val→ℝ,ContMDiff PC RModel ∞ Γ→(∀x,0<Γ x)→ActualOriginalScreenSolenoidalDensity A Γ→
 OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ→
 ∀(W:(x:↥c.val)→TangentSpace PC x)(Φ:↥c.val×ℝ→↥c.val),
 (∀i y:↥c.val,y∈(chartAt Ω i).source→chartAt Ω i y∈Metric.ball (chartAt Ω i i) (A i).d→
 mfderiv PC PC (chartAt Ω i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Ω i).symm) (chartAt Ω i y))→
 ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ→(∀x,Φ (x,0)=x)→
 (∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)→(∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t))→
 (∀s y,Γ (Φ (y,s))=Γ y)→
 (∀s x,∀v w:TangentSpace PC x,actualOriginalChargedTangentGram A (Φ (x,s))
  (mfderiv PC PC (fun z=>Φ (z,s)) x v) (mfderiv PC PC (fun z=>Φ (z,s)) x w)=actualOriginalChargedTangentGram A x v w)→
 (∃a>0,∀x,Φ (x,a)=x)→
 ∀(i:↥c.val)(K:Set (ℝ×Ω)),IsCompact K→K⊆Ioi (0:ℝ)×ˢ(chartAt Ω i).target→
 let S:={w:E|(axisRead 1 w,chargedGaussianAngleProjection w)∈K}
 ∀em:Bool,let b:=if em then H.F else H.g
  let h:=if em then actualCorotatingLimitingFaraday A Γ Φ i else actualCorotatingLimitingMetric A Γ W Φ i
  let g:=fun ε:ℝ=>restMassActualNativeSpacetimeTensorPull (originalChargedScaledCorotatingEvent j i Γ Φ ε) b
  ∃η>0,∀a b:Ix4,∀I:List Ix4,∃C₀≥0,∀ε∈Ioo (0:ℝ) η,∀w∈S,
    |gncActualOrdinaryWord I (fun q=>g ε q a b-h q a b) w|≤C₀*ε:=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q j A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per i K kc good S em b h g
 obtain ⟨σ,σp,periodic⟩:=the_metric_and_Faraday_coefficients_of_the_actual_normalized_corotating_writer_have_a_positive_scaled_time_period_on_every_fixed_positive_ratio_annulus_of_the_same_zero_gravity_end R c up T D ch u V N model period Γ gs.continuous gp Φ
 obtain ⟨m,hm⟩:=(kc.image (continuous_fst : Continuous (fun a:ℝ×Ω=>a.1))).bddAbove
 let B:=max m 1+1
 have bp:0<B:=by dsimp only [B];have k:=le_max_right m 1;linarith
 let O:=(axisRead 1) ⁻¹' Ioo (0:ℝ) B ∩ chargedGaussianAngleProjection ⁻¹' (chartAt Ω i).target
 have oo:IsOpen O:=(isOpen_Ioo.preimage (axisRead 1).continuous).inter ((chartAt Ω i).open_target.preimage chargedGaussianAngleProjection.continuous)
 have inc:S⊆O:=by
   intro w hw
   have mem:(axisRead 1 w,chargedGaussianAngleProjection w)∈K:=hw
   exact ⟨⟨(good mem).1,((hm (mem_image_of_mem Prod.fst mem)).trans (le_max_left _ _)).trans_lt (lt_add_one _)⟩,(good mem).2⟩
 have rr(q:E)(s:ℝ):axisRead 1 (q+s • eAxis 0)=axisRead 1 q:=by simp [axisRead,eAxis]
 have aa(q:E)(s:ℝ):chargedGaussianAngleProjection (q+s • eAxis 0)=chargedGaussianAngleProjection q:=by ext <;>simp [chargedGaussianAngleProjection,axisRead,eAxis]
 have os:∀z∈O,∀s:ℝ,z+s • eAxis 0∈O:=by intro z hz s;change axisRead 1 _∈Ioo (0:ℝ) B ∧ chargedGaussianAngleProjection _∈(chartAt Ω i).target;rw [rr,aa];exact hz
 have ss:∀z∈S,∀s:ℝ,z+s • eAxis 0∈S:=by intro z hz s;change (axisRead 1 _,chargedGaussianAngleProjection _)∈K;rw [rr,aa];exact hz
 obtain ⟨η,hp,orig⟩:=periodic B bp
 refine all_true_normalized_spacetime_jet_errors_on_the_whole_time_line_of_a_spatial_annulus_have_the_same_linear_rate_as_on_its_fundamental_time_slab g h O S oo inc os ss σ η σp hp (actualPhysicalCorotatingCompactFundamentalClockSlice σ K kc) ?_ ?_
 · intro ε ep z hz;have h₀:=orig i ε ep z hz.1;cases em
   · exact h₀.1
   · exact h₀.2
 · intro L lc lu
   exact the_original_metric_and_Faraday_form_of_the_same_counted_extreme_end_converge_at_linear_rate_in_every_four_dimensional_jet_to_their_actual_normalized_corotating_model_on_each_fixed_annulus R c up T tp D ch u V N model A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per i L lc (fun q ql=>⟨(lu ql).1.1,(lu ql).2⟩) em
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.both_true_fields_of_the_normalized_zero_gravity_material_end_have_a_uniform_linear_error_in_every_four_dimensional_native_jet_for_the_entire_time_line_on_every_finite_positive_ratio_annulus
