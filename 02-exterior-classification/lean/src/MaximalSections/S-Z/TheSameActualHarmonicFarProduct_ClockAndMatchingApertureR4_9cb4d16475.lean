import C30RTod5TheLiteralHarmonicStationaryTubeHasItsOwnInvertibleOriginalReadAndBothPhysicalClockCovectorsR5
import C30RTod5TheUnchangedActualHarmonicOuterMetricGivesItsOwnNativeSpacelikeBlockAndFutureConeR4
import C30RTod5TheSamePhysicalHarmonicTailsGiveAFillingFlatFrameAndNoSpuriousTimeNormalizationR3
import C30RTod5AnyActualEndWriterWithItsOwnClockAdaptedLinearColumnsPaysTheOriginalMatchingConeAndDepthTogether
import C30RTod5EachTrueSaturatedPhysicalEndEntersTheActualGlobalMatchingBookFromItsOwnLocalClockGerms

namespace EMClassification.Tod4
open Set Filter Function Matrix Topology Metric
open Tod3.Recovery Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H:ClassificationInput (M:=M) (S:=S)} {θ:ℝ}

private theorem c30rTod5_an_actual_far_orbit_has_its_original_future_Killing_vector_everywhere
    (u:H.FarLabel) (p:H.actualOutsideOpen)
    (eq:H.actualTailQuotient u=H.actualOrbitProjection p) :
    FutureTimelike H.g H.timeDirection p.val (H.T p.val) := by
  let q : H.actualOutsideOpen := (H.actualTailCut u).val
  have eq' : H.actualOrbitProjection q=H.actualOrbitProjection p := eq
  obtain ⟨s,S⟩ := Quotient.exact eq'
  have way : H.flow.eval s q.val=p.val := S
  have far : q.val∈endTail H.selectedEnd.ι H.R := ⟨u.val,u.property,(H.actualTailCut_val u).symm⟩
  rw [←way]
  exact H.futureGeneratorOnOriginalTailOrbit far s

/-- The real harmonic ADM tail of the one original physical receipt
has its own exact affine stationary time (zero on its true marked cut)
and its actual Euclidean log radius. Its uniformly open clock cone
is verified on the complete spacetime saturation in precisely the
same measured four columns. -/
theorem c30rTod5_one_unchanged_harmonic_outer_product_pays_its_full_actual_deep_clock_and_the_original_true_zero_time_cut
    (D:RestActualOriginalPhysicalEndReceipt H θ) (R B:ℝ) (Rp:D.productRadius≤R) (Rc:D.cutRadius≤R)
    (RB:R<B) (Bp:0<B)
    (k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (kt:k.target={x|R<‖x‖})
    (cut:∀ x∈k.target,(D.product (0,k.symm x)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice θ x))
    (raw:∀ q∈k.source, B<‖k q‖ → ∃ u:H.FarLabel,H.actualTailQuotient u=q) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    ContMDiffOn CutModel CutModel ∞ k k.source→ContMDiffOn CutModel CutModel ∞ k.symm k.target→
    ∃ T:ℝ,B<T ∧
      let U : Set (OrbitSpace H.flow H.outside):={q|q∈k.source∧T<‖k q‖}
      ∃ C : C30RTod5ActualDeepEndClock D U (fun q=>Real.log ‖k q‖),
      C.t=c30rTod5OriginalADMAffineClock D ∧
      ∀ x:SpaceModel,T<‖x‖ →
       (D.product (0,k.symm x)).val=restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart
          (restTimeWrittenSlice θ x) ∧ C.t (D.product (0,k.symm x)).val=0 := by
  classical
  intro ks ki
  let Q:=OrbitSpace H.flow H.outside
  letI : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  let t:=c30rTod5OriginalADMAffineClock D
  let ℓ:=c30rTod5OriginalADMLogDepth D k
  let I:=actualAxisRepack
  let W:=fun z:SpaceTimeModel=>(restMassActualProductChartRead D.product k D.a⁻¹ z).val
  let G:=restMassActualNativeSpacetimeTensorPull W H.g
  obtain ⟨A,A₀,S,RS,price⟩:=
    c30rTod5_the_actual_original_harmonic_retained_outer_end_pays_its_flat_metric_and_first_slots_in_one_physical_stationary_tube
      D R Rc Rp k kt cut ki
  let T:=max B (max S (max 1 (32*A)))+1
  have enough:max B (max S (max 1 (32*A)))<T:=lt_add_one _
  have Bt:B<T:=(le_max_left _ _).trans_lt enough
  have ST:S<T:=((le_max_left _ _).trans (le_max_right _ _)).trans_lt enough
  have oneT:1<T:=((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt enough
  have AT:32*A<T:=((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt enough
  let U:Set Q:={q|q∈k.source∧T<‖k q‖}
  let C₀:=(1+‖I.toContinuousLinearMap‖)*(1+‖I.symm.toContinuousLinearMap‖)
  let c:ℝ:=(1+3*32/(1/2:ℝ))⁻¹/C₀
  let m:=D.a*C₀
  have C₀p:0<C₀:=by dsimp only [C₀];positivity
  have cp:0<c:=by dsimp only [c];positivity
  have mp:0<m:=mul_pos D.a0 C₀p
  have productOrbit(p:H.actualOutsideOpen):H.actualOrbitProjection p=(D.product.symm p).2 := by
    have q:=D.orbit (D.product.symm p).1 (D.product.symm p).2
    rwa [Prod.mk.eta,D.product.apply_symm_apply] at q
  have g : ∀(p:H.actualOutsideOpen),H.actualOrbitProjection p∈U→
    ContMDiffAt STModel RModel ∞ t p.val ∧ ContMDiffAt STModel RModel ∞ ℓ p.val ∧
    (∀v:TVec p.val,FutureCausal H.g H.timeDirection p.val v→
      0<actualStationaryRealTangent (mfderiv STModel RModel t p.val v)) ∧
    ∃ L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      let T₀:=fderiv ℝ (actualGraphWriteOwnEndClock p.val L t) 0
      let R₀:=fderiv ℝ (actualGraphWriteOwnEndClock p.val L ℓ) 0
      Metric.ball T₀ (c*‖T₀‖)⊆H.actualGraphOwnScaledTemporalCone p.val L ∧ ‖R₀‖≤m*‖T₀‖ := by
    intro p P
    let q:=H.actualOrbitProjection p
    let x:=k q
    let s:=D.a*(D.product.symm p).1
    let z:=restTimeWrittenSlice s x
    have px : T<‖x‖ := P.2
    have one : 1<‖x‖ := oneT.trans px
    have ax : 32*A<‖x‖ := AT.trans px
    have xn : x≠0:=norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans one))
    have X : x∈k.target := k.map_source P.1
    have zz : restActualGraphProjection z=x := rest_actual_graph_projection_slice s x
    have Pz : W z=p.val := by
      have d := rest_mass_actual_product_chart_write_read_exact D.product k D.a⁻¹ (inv_ne_zero D.a0.ne') p
        (productOrbit p ▸ P.1)
      have w : restMassActualProductChartWrite D.product k D.a⁻¹ p=z := by
        unfold restMassActualProductChartWrite
        rw [inv_inv,←productOrbit p]
      exact congrArg Subtype.val (w ▸ d)
    obtain ⟨ys,jb,ts,ls,timeD,depthD,Tcol⟩:=
      c30rTod5_the_real_harmonic_ADM_tube_supplies_its_own_invertible_frame_and_unchanged_original_clock_and_log_covectors
        D k z (zz.symm ▸ X) (zz.symm ▸ xn) ks ki
    let J : SpaceTimeModel→L[ℝ]SpaceTimeModel:=mfderiv STModel STModel W z
    let L:=J.comp I.symm.toContinuousLinearMap
    let H₀:SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ:=(H.g (W z)).bilinearComp J J
    let B₀:(ℝ×SpaceModel)→L[ℝ](ℝ×SpaceModel)→L[ℝ]ℝ:=(H.g (W z)).bilinearComp L L
    have slots : ∀i j,|G z i j-originalRestFlatMetric i j|≤(1/32:ℝ) := by
      intro i j
      have h := ((price x (ST.trans px) s).2.2.1 i j).1
      exact h.trans ((div_le_iff₀ (zero_lt_one.trans one)).mpr (by linarith only [ax]))
    have ex (u v:ℝ×SpaceModel) :
        B₀ u v=frameTwoEval (G z) (I.symm u).ofLp (I.symm v).ofLp :=
      (norm_chartB_eq_bilinear_from_same_axes G z (I.symm u) (I.symm v) H₀ (fun _ _=>rfl)).symm.trans
        (kn_actual_original_frame_matrix_on_real_coordinate_vectors_equals_the_continuous_tensor_on_the_same_vectors
          G z (I.symm u).ofLp (I.symm v).ofLp).symm
    obtain ⟨small,sp⟩:=c30rTod5_a_far_original_harmonic_room_has_a_positive_spatial_block_and_bounded_full_pair_in_its_unchanged_written_four_axes
      B₀ G z slots ex
    obtain ⟨u,uq⟩:=raw q P.1 (Bt.trans px)
    have Ft := c30rTod5_an_actual_far_orbit_has_its_original_future_Killing_vector_everywhere u p uq
    have tip : FutureTimelike H.g H.timeDirection (W z) (L (1,0)) := by
      rw [show L (1,0)=D.a⁻¹ • H.T (W z) from Tcol]
      have ft : FutureTimelike H.g H.timeDirection (W z) (H.T (W z)) := Pz.symm ▸ Ft
      constructor
      · simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
        exact mul_neg_of_pos_of_neg (inv_pos.mpr D.a0) (mul_neg_of_pos_of_neg (inv_pos.mpr D.a0) ft.1)
      · simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
        exact mul_neg_of_pos_of_neg (inv_pos.mpr D.a0) ft.2
    have future : ∀v:TVec (W z),FutureCausal H.g H.timeDirection (W z) v→
        0<actualStationaryRealTangent (mfderiv STModel RModel t (W z) v) := by
      intro v V
      obtain ⟨w,rw⟩ := (jb.surjective.comp I.symm.surjective) v
      have e : L w=v := rw
      have pv := c30rTod5_the_positive_spatial_block_and_future_stationary_first_leg_orient_every_true_causal_vector
        H (W z) L (1/2:ℝ) (by norm_num) tip sp w (e.symm ▸ V)
      have dClock : (show SpaceTimeModel→L[ℝ]ℝ from mfderiv STModel RModel t (W z)) (L w)=D.a⁻¹*w.1 :=
        timeD w
      have hClock : 0<(show SpaceTimeModel→L[ℝ]ℝ from mfderiv STModel RModel t (W z)) (L w) :=
        dClock.symm ▸ mul_pos (inv_pos.mpr D.a0) pv
      exact e ▸ hClock
    have rd : ‖(show SpaceTimeModel→L[ℝ]ℝ from mfderiv STModel RModel ℓ (W z)).comp L‖≤D.a*D.a⁻¹ := by
      rw [mul_inv_cancel₀ D.a0.ne']
      exact depthD.trans (zz.symm ▸ ((inv_le_one₀ (zero_lt_one.trans one)).mpr one.le))
    obtain ⟨K,_,_,CC,KK⟩ :=
      c30rTod5_the_actual_original_clock_adapted_columns_use_their_own_scaled_relative_price_after_centering_the_same_material_writer
        H I W z (ys.mdifferentiableAt (by simp)) jb I.symm t ℓ
        (ts.mdifferentiableAt (by simp)) (ls.mdifferentiableAt (by simp))
        D.a⁻¹ (1/2:ℝ) 32 D.a (inv_pos.mpr D.a0) (by norm_num) (by norm_num) D.a0
        small sp timeD rd (fun v V=>future v V)
    refine ⟨Pz ▸ ts,Pz ▸ ls,?_ ,K,?_ ,?_⟩
    · exact (show _ from Pz ▸ future)
    · exact (show _ from Pz ▸ CC)
    · exact (show _ from Pz ▸ KK)
  obtain ⟨zero,aff⟩:=c30rTod5_the_actual_original_ADM_product_clock_is_affine_and_zero_on_its_own_chosen_cut D
  have depthRead(p:H.actualOutsideOpen) : ℓ p.val=Real.log ‖k (H.actualOrbitProjection p)‖ := by
    unfold ℓ c30rTod5OriginalADMLogDepth
    rw [actual_recovery_extended_DOC_read_on_its_physical_source,←productOrbit p]
  let E:=c30rTod5_actual_deep_end_clock_of_its_true_orbit_local_germs D U (fun q=>Real.log ‖k q‖)
    t ℓ c m cp mp (fun p _=>depthRead p) (fun p _=>aff p) g
  refine ⟨T,Bt,E,rfl,fun x X=>⟨cut x ?_,zero _⟩⟩
  rw [kt]
  exact RB.trans (Bt.trans X)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_unchanged_harmonic_outer_product_pays_its_full_actual_deep_clock_and_the_original_true_zero_time_cut
