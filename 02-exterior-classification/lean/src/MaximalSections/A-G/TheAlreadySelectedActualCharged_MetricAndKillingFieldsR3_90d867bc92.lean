import C30RTod5TheSameOriginalExtremeGNCMetricModelAndItsZeroLogarithmicTiltPayAUniformTrueNativeInverseTimeColumnR3
import C30RTod5TheWholeUniformTwoJetOfTheSameOriginalChargedExtremeXIsReadFromItsOwnNativeGNCWordExpansionR2
import C30RSeatEndsEveryActualExtremeCorotatingRatioRoomPaysItsOwnFourMetricDeterminantAndAllOriginalMetricFaradayAndStationaryOneJetPricesOnAllRealTimesForOneUniformPositiveRangeOfPhysicalScales
import C30RSeatEndsTheActualZeroGravityComparisonClockHasItsSameExactUnperturbedInverseTimeColumnAtEveryPositiveRatioAndItsOwnOriginalLaunchAngleR3
import C30RSeatEndsTheActualExtremeTravelCapKeepsTheFullOriginalNormalizedChargedModelAndBothTrueAngularMotionsOnItsOwnGaussianAndAngularScreen
import C30RTod5TheGenuinePhysicalWriterHasItsFullNativeRankFromItsOwnNondegeneratePullbackOfTheOriginalLorentzMetricR2
import C30RSeatEndsTheActualCorotatingStationaryGeneratorAndBothOriginalFieldsAreReadOnOneUniformPositivePhysicalSpacetimeRoomOnTheWholeTrueAnnulusAtEveryTimeR2
import C30RSeatEndsTheTrueExtremeCorotatingEndHasAnAllTimeUniformLinearErrorWithAllNativeDerivativesOfItsPhysicalMetricAndFaradayFieldOnEveryFixedSpatialRatioAnnulusR2
import C30RSeatEndsTheActualExtremeCorotatingLimitingMetricIsOneSmoothTimeIndependentFourMatrixInTheSameTrueLaunchAngleAndItsOwnPositiveRatioWithAnActualNegativeDeterminantThroughoutR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric C30RSeatEnds WedgeEdge
open ClassificationInput Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}

private theorem tod5_actual_four_vector_norm_is_bounded_by_four_times_its_literal_largest_angular_slot
    (u:E)(B:ℝ)(B0:0≤B)(h:∀i:Ix4,|u i|≤B):‖u‖≤4*B:=by
  rw [PiLp.norm_eq_of_L2]
  have a:∑i:Ix4,‖u i‖^2≤(4*B)^2:=by
    calc
      _≤∑_:Ix4,B^2:=Finset.sum_le_sum (fun i _=>by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) _)
      _≤_:=by
        norm_num [Ix4,Finset.sum_const,nsmul_eq_mul]
        nlinarith only [sq_nonneg B]
  exact (Real.sqrt_le_sqrt a).trans_eq (Real.sqrt_sq (by positivity))

private theorem tod5_same_native_word_smooth {U:Set E}(op:IsOpen U)(f:E→ℝ)(fs:ContDiffOn ℝ ∞ f U)(n:List Ix4):
    ContDiffOn ℝ ∞ (gncActualOrdinaryWord n f) U:=by
  induction n with
  | nil => exact fs
  | cons i n ih =>
    simpa only [gncActualOrdinaryWord,chartPartial] using
      (ih.fderiv_of_isOpen op (m:=∞) (by simp)).clm_apply
        (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : E=>eAxis i) U)

private theorem tod5_same_native_word_difference {U:Set E}(op:IsOpen U)(f g:E→ℝ)
    (fs:ContDiffOn ℝ ∞ f U)(gs:ContDiffOn ℝ ∞ g U)(n:List Ix4){z:E}(hz:z∈U):
    gncActualOrdinaryWord n (fun x=>f x-g x) z=gncActualOrdinaryWord n f z-gncActualOrdinaryWord n g z:=by
  induction n generalizing z with
  | nil => rfl
  | cons i n ih =>
    have locally:gncActualOrdinaryWord n (fun x=>f x-g x)=ᶠ[𝓝 z]
        fun w=>gncActualOrdinaryWord n f w-gncActualOrdinaryWord n g w:=
      by
        filter_upwards [op.eventually_mem hz] with w hw
        exact ih hw
    have df:=((tod5_same_native_word_smooth op f fs n).contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)
    have dg:=((tod5_same_native_word_smooth op g gs n).contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)
    simp only [gncActualOrdinaryWord,chartPartial]
    have hfd : fderiv ℝ (fun w=>gncActualOrdinaryWord n f w-gncActualOrdinaryWord n g w) z =
        fderiv ℝ (gncActualOrdinaryWord n f) z-fderiv ℝ (gncActualOrdinaryWord n g) z :=
      (df.hasFDerivAt.sub dg.hasFDerivAt).fderiv
    rw [locally.fderiv_eq,hfd]
    rfl

/-- Back in the unmodified physical charged Gaussian, all the prices
are for the identical selected ray and original (H.g,H.T).
The model/angle, exact signed generator, and ∞-time estimates come
from the given **single** registered normalized terminal packet. -/
theorem c30rTod5_the_same_registered_extreme_Gaussian_packet_pays_the_original_open_raw_physical_view_inverse_clock_and_full_metric_two_jets_before_the_alpha_change
    (R:OriginalC30RSignedDegreeSection H){P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    (c:edgeComponents R.sectionSet)[T2Space ↥c.val][CompactSpace ↥c.val][Nonempty ↥c.val][PreconnectedSpace ↥c.val]
    [SecondCountableTopology ↥c.val][MeasurableSpace ↥c.val][BorelSpace ↥c.val]
    (up:Bool)(T:ℝ)(tp:0<T)(per:∃t>0,∀y∈c.val,P t y=y)
    (D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
    (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(p:ℝ×↥c.val)→TVec (V p))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0)
    (write:ℝ→↥c.val→M):
    letI:=ch
    letI:IsManifold I₂ ∞ ↥c.val:=model.2.1
    let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V w,r • N w)
    ∀(A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H J i)
      (Γ:↥c.val→ℝ)(W:(y:↥c.val)→TangentSpace I₂ y)(Φ:↥c.val×ℝ→↥c.val),
    OriginalCurrentlyChosenExtremeTravelCapKeepsItsTrueNormalizedChargedReaders R c D J write ch A Γ W Φ→
    ∀(i:↥c.val)(K:Set (ℝ×Ω))(U:Set E)(r:ℝ),0<r→IsCompact K→IsOpen U→
    K⊆Ioo (0:ℝ) r×ˢMetric.ball (chartAt Ω i i) (A i).d→
    let π:E→L[ℝ]ℝ×Ω:=(axisRead 1).prod chargedGaussianAngleProjection
    U⊆π ⁻¹' K→
    let X:=originalChargedScaledCorotatingEvent J i Γ Φ
    let Q:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) H.g
    let θ:=chartAt Ω i
    let σ:=orientedStationaryTime up 1
    let plane:=fun w:ℝ×Ω=>θ (D.P.eval (orientedStationaryTime up w.1) (θ.symm w.2))
    let gen:=fun z:Ω=>fderiv ℝ plane (0,z) (1,0)
    let L:=fun ε (z:E)=>(ε*σ) • eAxis 0+(gen (chargedGaussianAngleProjection z)).1 • eAxis 2+
      (gen (chargedGaussianAngleProjection z)).2 • eAxis 3
    ∃η>0,∃ν>0,∃l>0,∃B≥0,
      (∀ε∈Ioo (0:ℝ) η,ContMDiffOn NativeSpaceTimeModel STModel ∞ (X ε) U ∧ MapsTo (X ε) U H.outside ∧
        ∀z∈U,(Q ε z).det≤ -ν ∧ ((Q ε z)⁻¹) 0 0≤ -l ∧
        mfderiv NativeSpaceTimeModel STModel (X ε) z (L ε z)=H.T (X ε z) ∧ axisRead 0 (L ε z)=ε*σ ∧ ‖L ε z‖≤B)∧
      ∀K₀:Set E,IsCompact K₀→K₀⊆U→
        ∃B₀≥0,∀ε∈Ioo (0:ℝ) η,∀i j:Ix4,∀n:ℕ,n≤2→∀z∈K₀,
           ‖iteratedFDeriv ℝ n (fun w=>Q ε w i j) z‖≤B₀:=by
  classical
  letI:=ch
  letI:IsManifold I₂ ∞ ↥c.val:=model.2.1
  intro J A Γ W Φ complete i K U r rp Kc Uo sub π ku X Q θ σ plane gen L
  obtain ⟨owns,gs,gp,pde,_,pinv,rad,rW,sm,zero,ic,grp,inv,iso,φper,stat,comm,wr⟩:=complete
  let Z:=Ioi (0:ℝ)×ˢMetric.ball (θ i) (A i).d
  have subZ:K⊆Z:=fun p hp=>⟨(sub hp).1.1,(sub hp).2⟩
  have subT:K⊆Ioi (0:ℝ)×ˢθ.target:=fun p hp=>⟨(sub hp).1.1,(A i).sub ((A i).ball (Metric.ball_subset_closedBall (sub hp).2))⟩
  obtain ⟨ηw,ηwp,words⟩:=
    both_true_fields_of_the_normalized_zero_gravity_material_end_have_a_uniform_linear_error_in_every_four_dimensional_native_jet_for_the_entire_time_line_on_every_finite_positive_ratio_annulus
      R c up per T tp D ch u V N model A owns Γ gs gp pde rad W Φ rW sm zero ic grp inv iso φper i K Kc subT false
  obtain ⟨ref,refSm,refRead,_⟩:=
    the_true_corotating_limiting_four_metric_is_a_single_smooth_function_of_its_same_spatial_ratio_and_launch_angle_everywhere_in_that_positive_native_room
      A owns Γ gs gp pde rad W Φ rW sm zero ic grp inv iso stat i
  obtain ⟨dual,dualC,dualRead,dualNeg⟩:=
    the_original_corotating_charged_Gaussian_metric_has_its_true_spatially_continuous_limit_and_its_exact_strict_inverse_time_column_at_all_positive_launch_ratios
      A owns Γ gs gp pde rad W Φ rW sm zero ic grp inv iso stat i
  have neg(p:ℝ×Ω)(hp:p∈K): (dual p).det<0 ∧ ((dual p)⁻¹) 0 0<0:=by
    obtain ⟨b,eq⟩:=dualNeg p (subZ hp)
    rw [c30rTod5_the_same_genuine_extreme_zero_logarithmic_tilt_of_its_actual_coordinate_clock_is_exactly_the_native_inverse_time_entry] at eq
    exact ⟨b,eq.trans_lt (neg_lt_zero.mpr (one_div_pos.mpr (mul_pos (gp _) (sq_pos_of_pos (subZ hp).1))))⟩
  obtain ⟨ηl,ηlp,_,l,lp,clk⟩:=
    c30rTod5_the_true_native_negative_time_slot_of_the_actual_extreme_metric_is_uniform_on_the_same_compact_positive_material_footprint
      Q dual K Kc (fun p hp=>(subZ hp).1) (dualC.mono subZ) neg ηw ηwp (fun a b=>by
        obtain ⟨B,B0,wr⟩:=words a b []
        refine ⟨B,B0,fun ε ep z hz=>?_⟩
        have h:=wr ε ep z hz
        change |Q ε z a b-actualCorotatingLimitingMetric A Γ W Φ i z a b|≤_ at h
        rw [dualRead z (subZ hz)] at h
        exact h)
  obtain ⟨ηd,ηdp,ν,νp,B,B1,measure⟩:=
    every_true_normalized_extreme_ratio_annulus_owns_a_uniform_original_metric_determinant_and_all_written_metric_Faraday_and_stationary_one_jet_bounds_on_its_entire_physical_time_axis
      R c up per T tp D ch u V N model A owns Γ gs gp pde rad W Φ rW sm zero ic grp inv iso φper pinv comm stat i K Kc subZ
  obtain ⟨ηt,ηtp,drift⟩:=
    each_actual_normalized_corotating_spacetime_writer_is_smooth_inside_the_original_exterior_and_its_own_scaled_generator_maps_to_the_original_Killing_field_on_an_entire_positive_time_cylinder
      R c up T D ch u V N model A Γ Φ gs gp sm pinv comm r rp
  let η:=min 1 (min ηw (min ηl (min ηd ηt)))
  have ηp:0<η:=lt_min zero_lt_one (lt_min ηwp (lt_min ηlp (lt_min ηdp ηtp)))
  have e1 {ε:ℝ}(e:ε∈Ioo (0:ℝ) η):ε<1:=e.2.trans_le (min_le_left _ _)
  have ew {ε:ℝ}(e:ε∈Ioo (0:ℝ) η):ε∈Ioo (0:ℝ) ηw:=
    ⟨e.1,e.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have el {ε:ℝ}(e:ε∈Ioo (0:ℝ) η):ε∈Ioo (0:ℝ) ηl:=
    ⟨e.1,e.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have ed {ε:ℝ}(e:ε∈Ioo (0:ℝ) η):ε∈Ioo (0:ℝ) ηd:=
    ⟨e.1,e.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))⟩
  have et {ε:ℝ}(e:ε∈Ioo (0:ℝ) η):ε∈Ioo (0:ℝ) ηt:=
    ⟨e.1,e.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))⟩
  let O:=((axisRead 1) ⁻¹' Ioo (0:ℝ) r)∩chargedGaussianAngleProjection ⁻¹' θ.target
  have uO:U⊆O:=fun z u=>⟨(sub (ku u)).1,(subT (ku u)).2⟩
  have S(ε:ℝ)(e:ε∈Ioo (0:ℝ) η):
      ContMDiffOn NativeSpaceTimeModel STModel ∞ (X ε) U∧MapsTo (X ε) U H.outside:=
    ⟨((drift i).2 ε (et e)).1.mono uO,fun z hz=>((drift i).2 ε (et e)).2.1 (uO hz)⟩
  have b0:0≤B:=zero_le_one.trans B1
  refine ⟨η,ηp,ν,νp,l,lp,4*B,(by positivity),?_,?_⟩
  · intro ε ep
    obtain ⟨O',L',_,kO,_,_,_,t',m'⟩:=measure ε (ed ep)
    refine ⟨(S ε ep).1,(S ε ep).2,?_⟩
    intro z hz
    have zk:π z∈K:=ku hz
    have Ht:=((drift i).2 ε (et ep)).2.2 z (uO hz)
    have jinj:Function.Injective (mfderiv NativeSpaceTimeModel STModel (X ε) z):=
      (c30rTod5_the_same_actual_physical_spacetime_writer_has_full_native_rank_from_its_own_nondegenerate_lorentz_pull
        H.g (X ε) z (isUnit_iff_ne_zero.mpr ((m' z zk).1.trans_lt (neg_lt_zero.mpr νp)).ne)).1
    have eq:L ε z=L' z:=jinj (Ht.trans (t' z (kO zk)).symm)
    have row:axisRead 0 (L ε z)=ε*σ:=by simp [L,axisRead,eAxis]
    refine ⟨(m' z zk).1,(clk ε (el ep) z zk).2,Ht,row,?_⟩
    rw [eq]
    exact tod5_actual_four_vector_norm_is_bounded_by_four_times_its_literal_largest_angular_slot (L' z) B b0
      (fun i=>(m' z zk).2 i 0 0 |>.2.2.1)
  · intro K₀ K₀c K₀U
    let g₀:=actualCorotatingLimitingMetric A Γ W Φ i
    have g₀s(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>g₀ z i j) U:=by
      refine ((refSm i j).comp π.contDiff.contDiffOn (fun z hz=>subZ (ku hz))).congr ?_
      intro z hz
      exact congrArg (fun d:FourMatrix=>d i j) (refRead z (subZ (ku hz)))
    obtain ⟨_,B₀,B₀0,price⟩:=
      c30rTod5_the_actual_four_metric_on_the_literal_extreme_spacetime_writer_owns_its_full_two_jet_from_the_same_GNC_annular_expansion
        H X g₀ U K₀ Uo K₀c K₀U η ηp S g₀s (fun i j n=>by
          obtain ⟨C,C0,h⟩:=words i j n
          refine ⟨C,C0,fun ε ep z hz=>?_⟩
          have gs:ContDiffOn ℝ ∞ (fun z=>Q ε z i j) U:=
            rest_mass_actual_native_spacetime_tensor_smooth_of_actual_tensor (X ε) H.g H.g_smooth U Uo (S ε ep).1 i j
          have rate:=h ε (ew ep) z (ku (K₀U hz))
          change |gncActualOrdinaryWord n (fun z=>Q ε z i j-g₀ z i j) z|≤C*ε at rate
          rw [tod5_same_native_word_difference Uo _ _ gs (g₀s i j) n (K₀U hz)] at rate
          exact rate)
    exact ⟨B₀,B₀0,fun ε ep=>price ε ⟨ep.1,lt_min ep.2 (e1 ep)⟩⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_registered_extreme_Gaussian_packet_pays_the_original_open_raw_physical_view_inverse_clock_and_full_metric_two_jets_before_the_alpha_change
