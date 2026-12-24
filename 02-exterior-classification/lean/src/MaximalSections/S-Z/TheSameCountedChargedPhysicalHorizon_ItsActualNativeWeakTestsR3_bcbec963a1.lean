import C30RTod5AllActualPointsOfTheSameChargedMeasuredHorizonHaveRetainedExactSmoothUniformlyEllipticAdjointRoomsR2
import C30RTod5TheSameChargedMeasuredAtlasPaysEveryTrueCompactAdjointTestThroughItsOwnLowOrderPhysicalCurrentR4
import C30RTod5TheSameActualChargedAngularPatchDeterminesEverySmoothAffineSquareCoefficientAndReadsItsLiteralIntrinsicTrialPairR4
import C30RTod5TheSameOriginalAngularPhysicalPairingAndAllItsMeasuredTrialSquaresPayTheGenuineUnitWeakKernelInTheExactGlobalAreaR3
import C30RTod5TheOriginalMeasuredScreenWeakIdentityProducesOneGlobalSmoothPhysicalDensityR5

namespace EMClassification.Tod4
open C30RSeatEnds ClassificationInput WedgeEdge Set Function Filter Topology TopologicalSpace MeasureTheory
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

/-- The original charged Gaussian generates one nonzero smooth
signed weak scalar. Every chart point retains its own correctly
weighted test operator. Positivity and the true stationary average
are subsequent steps, neither is an input here. -/
theorem c30rTod5_the_original_charged_horizon_owns_one_nonzero_smooth_density_with_all_of_its_actual_adjoint_tests
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×Y→M}(A:(i:Y)→OriginalNativeChargedHorizonRoom H j i)
    (B:C30RTod5ActualChargedMeasuredTrialBook A)
    (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i)):
    ∃ R:(i:Y)→(z:E₂)→z∈(B.B.chart i).target→C30RTod5ActualChargedAdjointRoom A B i z,
      ∃ f:Y→ℝ,ContMDiff I₂ I₁ ∞ f ∧ (∃x,f x≠0) ∧
      ∀i z (Z:z∈(B.B.chart i).target) (p:E₂→ℝ),ContDiff ℝ ∞ p→HasCompactSupport p→
        tsupport p⊆(R i z Z).O→
        (∫x,f x*(c30rTod5ActualCompactAngularAreaTest B.B i
          (c30rTod5EuclideanAngularWeakOperator (R i z Z).a (R i z Z).b p)) x ∂B.μ)=0 := by
  classical
  let μ:=B.μ
  letI:IsFiniteMeasure μ:=B.finite
  letI:μ.IsOpenPosMeasure:=B.openPositive
  let e:=B.B.chart
  let R(i:Y)(z:E₂)(Z:z∈(e i).target):C30RTod5ActualChargedAdjointRoom A B i z:=
    Classical.choice (c30rTod5_every_point_on_every_true_charged_angular_chart_has_its_own_exact_retained_adjoint_room A B owns i z Z)
  let I:Type _:=Σ i:Y,↥((e i).target)
  let room(l:I):=R l.1 l.2.val l.2.property
  let T:Type _:=Σ l:I,{p:E₂→ℝ // ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧ tsupport p⊆(room l).O}
  let w(t:T):E₀:=⟨⟨c30rTod5ActualGlobalCompactAngularTest (e t.1.1) t.2.val,
    (c30rTod5_the_same_compact_written_angular_test_is_one_global_smooth_trial_with_its_literal_physical_support _ (B.forward _) _
       t.2.property.1 t.2.property.2.1 (t.2.property.2.2.trans (room t.1).actual)).1.continuous⟩,
    (c30rTod5_the_same_compact_written_angular_test_is_one_global_smooth_trial_with_its_literal_physical_support _ (B.forward _) _
       t.2.property.1 t.2.property.2.1 (t.2.property.2.2.trans (room t.1).actual)).1⟩
  let δ(i:Y)(z:E₂)(Z:z∈(e i).target):0<B.B.realDensity i z:=(B.density i z Z).2
  let D₀(t:T):=c30rTod5EuclideanAngularWeakOperator (room t.1).a (room t.1).b t.2.val
  let q:=fun t:T=>c30rTod5ActualCompactAngularAreaTest B.B t.1.1 (D₀ t)
  have supp(t:T):tsupport (D₀ t)⊆tsupport t.2.val:=
    (c30rTod5_the_whole_adjoint_angular_test_is_smooth_and_has_no_support_beyond_its_true_compact_test
      (room t.1).a (room t.1).b (room t.1).aS (room t.1).bS _ t.2.property.1).2
  have nt(t:T):∃ N:Lp ℝ 2 μ→L[ℝ]ℝ,∀ u,N u=∫x,u x*q t x ∂μ:=by
    have h:=c30rTod5_the_whole_adjoint_angular_test_is_smooth_and_has_no_support_beyond_its_true_compact_test
      (room t.1).a (room t.1).b (room t.1).aS (room t.1).bS _ t.2.property.1
    have kit:=c30rTod5_the_actual_compact_chart_test_is_a_continuous_linear_form_on_the_original_angular_area_L2
      B.B t.1.1 μ (δ t.1.1) (D₀ t) h.1.continuous
      (t.2.property.2.1.of_isClosed_subset isClosed_closure h.2)
      (h.2.trans (t.2.property.2.2.trans (room t.1).actual))
    exact kit.2.2
  choose N Nread using nt
  let pair:=fun (u v:E₀)(x:Y)=>(show ℝ from mfderiv I₂ I₁ v.val x (B.current u x))
  have readPair(u v:E₀):=c30rTod5_one_intrinsic_first_order_angular_drift_has_the_same_continuous_actual_test_pairing_in_every_native_room
    A u.val v.val u.property v.property (B.current u) (B.currentRead u)
  have tc(u:E₀)(t:T):(-N t) (c30rTod5ActualMeasuredAngularTrialMap μ u)=∫x,pair u (w t) x ∂μ:=by
    let L:=room t.1
    let ℓ:=t.1.1
    have us:ContDiffOn ℝ ∞ (u.val∘(e ℓ).symm) (e ℓ).target:=by
      intro z Z
      exact (contMDiffAt_iff_contDiffAt.mp ((u.property _).comp z
        ((B.inverse ℓ).contMDiffAt ((e ℓ).open_target.mem_nhds Z)))).contDiffWithinAt
    obtain ⟨g,gs,gR⟩:=L.extend _ us
    have tr:=c30rTod5_a_local_compact_adjoint_test_of_the_same_original_charged_measure_is_exactly_the_negative_intrinsic_first_order_pair
      A B ℓ L.O L.O.isOpen L.actual L.a L.b L.aS L.bS L.aRead L.bRead t.2.val t.2.property.1
      t.2.property.2.1 t.2.property.2.2 u g gs gR
    change -(N t (c30rTod5ActualMeasuredAngularTrialMap μ u))=_
    rw [Nread]
    have r:(∫x,(c30rTod5ActualMeasuredAngularTrialMap μ u) x*q t x ∂μ)=∫x,u.val x*q t x ∂μ:=
      integral_congr_ae ((ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ u.val).mono (fun x h=>congrArg (fun g=>g*q t x) h))
    rw [r,tr,neg_neg]
    rfl
  have quadratic(i:Y)(y:Ω)(Y:y∈Metric.ball (chartAt Ω i i) (A i).d):
      ∀v:Ω,v≠0→0<c30rTod5ActualScreenDualPair ((A i).A.a (chargedGaussianAngleInjection y))
        ((A i).A.b (chargedGaussianAngleInjection y)) ((A i).A.c (chargedGaussianAngleInjection y)) v v:=by
    let r:=A i
    let p:=chargedGaussianAngleInjection y
    have mem:p∈originalChargedGaussianWrittenRoom r.δ r.O:=by
      have rdy:actualSingleNullCollarRead p=(0,0,y):=by
        ext <;> simp [p,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
      rw [originalChargedGaussianWrittenRoom,Set.mem_preimage,rdy]
      have pδ:=r.positive.1.trans_le r.width
      exact ⟨⟨neg_lt_zero.mpr pδ,pδ⟩,mem_univ _,r.ball (Metric.ball_subset_closedBall Y)⟩
    have h:0<r.A.a p∧0<gncScreenDet (r.A.a p) (r.A.b p) (r.A.c p):=(owns i).2.2.2.2.2 p mem
    exact c30rTod5_the_same_positive_first_screen_slot_and_determinant_make_its_two_dimensional_quadratic_strict
      (r.A.a p) (r.A.b p) (r.A.c p) h.1 h.2
  obtain ⟨v,v1,vtest⟩:=c30rTod5_the_actual_finite_measured_angular_atlas_solves_every_true_adjoint_test_reading_its_one_physical_pairing
    B.B μ B.area δ B.forward B.inverse pair (fun u v=>(readPair u v).1) (fun i S=>by
      obtain ⟨a,b,c,h,k,as,bs,cs,hs,ks,ps,reads⟩:=
        c30rTod5_the_affine_trial_square_reads_all_five_smooth_coefficients_and_its_one_actual_intrinsic_screen_pair
           A B.B μ i S (B.chart i) (quadratic i)
      refine ⟨a,b,c,h,k,as.continuousOn,bs.continuousOn,cs.continuousOn,hs.continuousOn,ks.continuousOn,ps,?_⟩
      intro u v z Z
      have p:(S.e.symm z)∈(e i).source:=S.source ▸ S.e.map_target Z
      rw [show e i=B.B.chart i from rfl,B.chart i] at p
      exact (reads u.val v.val u.property v.property z Z).trans ((readPair u v).2 _ _ p.1.1 p.1.2).symm)
    w (fun t=> -N t) tc
  have vweak(t:T):(∫x,v x*q t x ∂μ)=0:=by
    rw [←Nread]
    have e:=vtest t
    change -(N t v)=0 at e
    exact neg_eq_zero.mp e
  let center(i:Y):I:=⟨i,e i i,(e i).map_source (B.B.centered i)⟩
  let qR(i:Y):=room (center i)
  have wInit(i:Y)(V:Opens E₂)(VO:(V:Set E₂)⊆(qR i).O)
      (p:E₂→ℝ)(ps:ContDiff ℝ ∞ p)(pc:HasCompactSupport p)(pt:tsupport p⊆V) :
      (∫ x in (e i).source∩(e i)⁻¹' (V:Set E₂),
        v x*(c30rTod5EuclideanAngularWeakOperator (qR i).a (qR i).b p (e i x)/B.B.realDensity i (e i x)) ∂μ)=0:=by
    let t:T:=⟨center i,p,ps,pc,pt.trans VO⟩
    have w:=vweak t
    let U:=(e i).source∩(e i)⁻¹'(V:Set E₂)
    have Uo:IsOpen U:=(e i).continuousOn.isOpen_inter_preimage (e i).open_source V.isOpen
    rw [←integral_indicator Uo.measurableSet]
    convert w using 1
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    change U.indicator (fun x=>v x*(D₀ t (e i x)/B.B.realDensity i (e i x))) y=v y*q t y
    by_cases Y:y∈(e i).source
    · have qt:q t y=D₀ t (e i y)/B.B.realDensity i (e i y):=indicator_of_mem Y _
      rw [qt]
      by_cases B':e i y∈V
      · exact indicator_of_mem (show y∈U from ⟨Y,B'⟩) _
      · rw [indicator_of_notMem (show y∉U from fun h=>B' h.2)]
        have dz:D₀ t (e i y)=0:=image_eq_zero_of_notMem_tsupport (fun h=>B' (pt (supp t h)))
        rw [dz,zero_div,mul_zero]
    · rw [indicator_of_notMem (show y∉U from fun h=>Y h.1),show q t y=0 from indicator_of_notMem Y _,mul_zero]
  obtain ⟨f,fs,fv,_,_,nz⟩:=c30rTod5_one_measured_density_with_its_native_weak_angular_tests_has_one_smooth_physical_representative
    B.B μ B.area δ B.forward v (Lp.stronglyMeasurable v).measurable (Lp.memLp v)
    (fun i=>(qR i).O) (fun i=>(qR i).contains) (fun i=>(qR i).actual)
    (fun i=>(qR i).a) (fun i=>(qR i).b) (fun i=>(qR i).aS) (fun i=>(qR i).bS)
    (fun i z h k l=>(qR i).sym z h k l)
    (fun i=>(qR i).c) (fun i=>(qR i).pc) (fun i=>(qR i).cOne) (fun i=>(qR i).ell) wInit
  have vnot:¬(v:Y→ℝ)=ᵐ[μ] (fun _=>0):=by
    intro h
    have eq:v=0:=Lp.ext (h.trans (Lp.coeFn_zero ℝ (2:ℝ≥0∞) μ).symm)
    rw [eq,norm_zero] at v1
    exact zero_ne_one v1
  refine ⟨R,f,fs,nz vnot,?_⟩
  intro i z Z p ps pc pt
  let t:T:=⟨⟨i,z,Z⟩,p,ps,pc,pt⟩
  change (∫x,f x*q t x ∂μ)=0
  exact (integral_congr_ae (fv.mono (fun y h=>congrArg (fun z=>z*q t y) h))).trans (vweak t)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_charged_horizon_owns_one_nonzero_smooth_density_with_all_of_its_actual_adjoint_tests