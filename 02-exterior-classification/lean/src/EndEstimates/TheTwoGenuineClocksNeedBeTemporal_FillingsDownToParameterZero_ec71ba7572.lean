import C30RSeatSpin.OriginalPhysicalTheSameSignedStationaryClockGivesTheVerySameAbsoluteNativeAngleAndPaysTheOtherActualReferenceClock
import C30RSeatSpin.OriginalPhysicalTheOneLatePhysicalComparisonClockPaysItsUniformNativeJetReserveOnEveryTrueCompactCofinalTileR2
import C30RTod6TheRealTimelikeOriginalOrbitBoundsTheFullNativeAngleOfItsContactGraphWithEveryFixedTemporalClockBeforeChoosingTheVanishingParameter
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S]
 [ChartedSpace SpaceTimeModel M][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

/-- Keep the true compact parameter/event window before selecting a graph.
Either clock is only required to have its measured pressure margin at the
*actual* sample being estimated; no positivity on the interpolation between
sampled parameters or off the inner cut is required. There is no δ in
this estimate and no common time hand for the two observations is assumed. -/
theorem c30rTod6_the_actual_compact_inner_rim_only_uses_positive_time_pressures_at_its_chosen_points_to_transport_the_affine_angle_to_the_same_original_reference_through_zero
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)(p:C30RBase H)
 (w:SpaceModel→ℝ)(V:Set SpaceModel)(Vo:IsOpen V)(smooth:ContDiffOn ℝ ∞ w V)(c:ℝ)
 (K:Set (ℝ×SpaceTimeModel))(Kc:IsCompact K)
 (src:∀z∈K,c30rInsideSource H p z.2)
 (band:∀z∈K,z.1∈Icc (0:ℝ) 1)
 (proper:∀z∈K,c30rOriginalF H (c30rSourceRoom N p z.2)<1)
 (locV:∀z∈K,(actualAxisRepack z.2).2∈V)
 (a l m:ℝ)(ap:0<a)(lp:0<l)(mp:0≤m):
 let G:=c30rGSharpFromOriginal N Q p
 let θ:=c30rTod5TrueComparisonClock w c
 ∃D≥0,∀z∈K,
 a≤graphActualClockSquare (G z.1) (axisRead 0) z.2→l≤graphActualClockSquare (G z.1) θ z.2→
 ∀n:SpaceTimeModel,chartB (G z.1) z.2 n n= -1→
 |chartB (G z.1) z.2 n (graphActualTemporalObserver (G z.1) (axisRead 0) z.2)|≤m→
 |chartB (G z.1) z.2 n (graphActualTemporalObserver (G z.1) θ z.2)|≤D:=by
  classical
  intro G θ
  let π:SpaceTimeModel→L[ℝ]SpaceModel:=(ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
  let O:=π ⁻¹' V
  have oo:IsOpen O:=Vo.preimage π.continuous
  let W:=c30rTod5ActualOpenRawSharpRoom N Q p ∩ Prod.snd ⁻¹' O
  obtain ⟨ro,rs,frames⟩:=c30rTod5_the_original_open_sharp_parameter_room_is_one_full_native_Lorentz_chart_family N Q p
  have kw:K⊆W:=by
    intro z hz
    exact ⟨c30rTod5_the_closed_actual_parameter_interval_lives_inside_one_genuinely_open_original_metric_room_where_expected
      N Q p z.2 (src z hz) z.1 (band z hz) (Or.inr (proper z hz)),locV z hz⟩
  have gs(i j:Ix4):ContDiffOn ℝ ∞ (fun z:ℝ×SpaceTimeModel=>G z.1 z.2 i j) W:=(rs i j).mono inter_subset_left
  have dd(z:ℝ×SpaceTimeModel)(hz:z∈W):(G z.1 z.2).det≠0:=(frames z hz.1).1.ne
  have tc:ContDiffOn ℝ 2 θ O:=by
    change ContDiffOn ℝ 2 (fun z:SpaceTimeModel=>axisRead 0 z-w (π z)+c) O
    exact ((axisRead 0).contDiff.contDiffOn.sub ((smooth.of_le (by simp)).comp π.contDiff.contDiffOn (fun _ h=>h))).add contDiffOn_const
  let P: (SpaceTimeModel→ℝ)→ℝ×SpaceTimeModel→ℝ:=fun f z=>graphActualClockSquare (G z.1) f z.2
  have pc(f:SpaceTimeModel→ℝ)(fs:ContDiffOn ℝ 2 f O):ContinuousOn (P f) K:=by
    have df:ContinuousOn (fderiv ℝ f) O:=(fs.fderiv_of_isOpen oo (m:=1) (by norm_num)).continuousOn
    let b(i:Ix4)(z:ℝ×SpaceTimeModel):ℝ:=graphActualClockCovector f z.2 i
    have cov(i:Ix4):ContinuousOn (b i) K:=
      (df.comp continuous_snd.continuousOn (fun z hz=>(kw hz).2)).clm_apply continuousOn_const
    have iv(i j:Ix4):ContinuousOn (fun z:ℝ×SpaceTimeModel=>((G z.1 z.2)⁻¹) i j) K:=
      (actualMatrix_inverse_coefficient_contDiffOn W (fun z:ℝ×SpaceTimeModel=>G z.1 z.2) gs dd i j).continuousOn.mono kw
    change ContinuousOn (fun z:ℝ×SpaceTimeModel=>-dotProduct (fun i=>b i z) ((G z.1 z.2)⁻¹ *ᵥ (fun i=>b i z))) K
    simp only [Matrix.mulVec,dotProduct]
    exact (continuousOn_finsetSum _ (fun i _=>(cov i).mul
      (continuousOn_finsetSum _ (fun j _=>(iv i j).mul (cov j))))).neg
  let S:=K∩(P (axisRead 0)) ⁻¹' Ici a
  let L:=S∩(P θ) ⁻¹' Ici l
  have ab:ContDiffOn ℝ 2 (axisRead 0) O:=(axisRead 0).contDiff.contDiffOn
  have Sc:IsCompact S:=Kc.of_isClosed_subset ((pc _ ab).preimage_isClosed_of_isClosed Kc.isClosed isClosed_Ici) inter_subset_left
  have Lc:IsCompact L:=Sc.of_isClosed_subset (((pc _ tc).mono inter_subset_left).preimage_isClosed_of_isClosed Sc.isClosed isClosed_Ici) inter_subset_left
  have lK:L⊆K:=fun _ hz=>hz.1.1
  have sym(z:ℝ×SpaceTimeModel)(hz:z∈L):(G z.1 z.2).transpose=G z.1 z.2:=(frames z (kw (lK hz)).1).2.1
  have lor(z:ℝ×SpaceTimeModel)(hz:z∈L):∃J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀u v,chartB (G z.1) z.2 u v=graphMinkowskiPair (J u) (J v):=by
    obtain ⟨_,sy,J,rJ⟩:=frames z (kw (lK hz)).1
    exact ⟨J,fun u v=>(c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator (G z.1) z.2 u v sy).symm.trans (rJ u v)⟩
  obtain ⟨D,Dp,bound⟩:=c30rTod2_the_actual_compact_bridge_of_two_real_temporal_clocks_consumes_the_unsigned_native_angle_on_the_same_unit_normal
    G (axisRead 0) θ L Lc W (lK.trans kw) O oo (fun _ h=>h.2) gs dd ab tc sym lor
    (fun _ hz=>ap.trans_le hz.1.2) (fun _ hz=>lp.trans_le hz.2) m mp
  exact ⟨D,Dp,fun z hz h₀ ht=>bound z ⟨⟨hz,h₀⟩,ht⟩⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_actual_compact_inner_rim_only_uses_positive_time_pressures_at_its_chosen_points_to_transport_the_affine_angle_to_the_same_original_reference_through_zero
