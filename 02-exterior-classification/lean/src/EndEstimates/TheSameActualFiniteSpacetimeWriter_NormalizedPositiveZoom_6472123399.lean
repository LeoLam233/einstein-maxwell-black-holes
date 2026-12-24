import C30RTod6EveryRealPositiveFiniteEndWriterSuppliesAnOpenJointParameterRoomForItsOriginalSharpMetricIncludingBothEndpointsWithoutContinuingThePhysicalSolution
import C30RTod6TheUnchangedPhysicalFiniteZoomAlreadyGivesAllFourOriginalLorentzLegsAndNegativeDeterminantOnTheWholeRealErnstParameterChamberFromItsOneUndeformedImmersion
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform Tod3.StationaryPrimitive Tod3.SpinClifford Tod3.Recovery TopologicalSpace
open scoped BigOperators Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "Y" => (Fin 8→ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

private theorem firstFivePhysicalEndRowsControlTheActualParameter6
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)(x:M)(s:ℝ)(p:Y)
 (h0:p 0=s)(h1:p 1=c30rOriginalF H x)(h2:p 2=Q.a x)(h3:p 3=Q.b x)(h4:p 4=Q.ψ x)
 (room:p∈actualSharpEightOpen):
 sharpQ (c30rSourceLambda s) (c30rOriginalF H x)≠0 ∧ 0<c30rSharpFactor Q s x:=by
 have q : actualSharpEightQ p=sharpQ (c30rSourceLambda s) (c30rOriginalF H x):=by
   unfold actualSharpEightQ actualSharpEightLambda c30rSourceLambda sharpQ
   rw [h0,h1]
 have d : actualSharpEightD p=actualPhysicalD H Q.a Q.b Q.ψ s x:=by
   unfold actualSharpEightD
   rw [h0,h1,h2,h3,h4]
   simp only [c30rOriginalF,actualPhysicalD,Function.comp_apply,Complex.normSq_apply,actualPhysicalChi,denominator,actualPhysicalErnst,
     Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,Complex.div_ofNat_re,Complex.one_re,
     Complex.add_im,Complex.mul_im,Complex.sub_im,Complex.div_ofNat_im,Complex.one_im]
   ring
 have qp:0<sharpQ (c30rSourceLambda s) (c30rOriginalF H x):=q ▸ room.2.1
 have dp:0<actualPhysicalD H Q.a Q.b Q.ψ s x:=d ▸ room.2.2
 exact ⟨qp.ne',mul_pos (Real.rpow_pos_of_pos (div_pos dp qp) _) dp⟩

/-- The same real material four-frame, not a guessed smooth family of
Lorentz metrics, produces a genuine open parameter/spacetime page around
both physical endpoints for the normalized end geometry. Every event is
the original X at the displaced angular foot, with its actual Killing and
three Ernst data and just a single original four-column immersion test. -/
theorem c30rTod6_each_original_undeformed_positive_end_immersion_produces_one_open_joint_smooth_and_Lorentz_normalized_four_metric_room_containing_both_physical_endpoints
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)(X:E→M)
 (U:Opens E)(g:Cov2)(v:E→E)(a b ψ:E→ℝ)
 (readG:∀z∈U,g z=restMassActualNativeSpacetimeTensorPull X H.g z)
 (push:∀z∈U,mfderiv STModel STModel X z (v z)=H.T (X z))
 (readP:∀z∈U,a z=Q.a (X z) ∧ b z=Q.b (X z) ∧ ψ z=Q.ψ (X z))
 (gs:∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>g z i j) U)(vs:ContDiffOn ℝ ∞ v U)
 (as_:ContDiffOn ℝ ∞ a U)(bs:ContDiffOn ℝ ∞ b U)(ps:ContDiffOn ℝ ∞ ψ U)
 (fn:∀z∈U,c30rOriginalF H (X z)<1)(μ ν κ ε:ℝ)(y:Ω)(Z:Opens E):
 let f:=fun z:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z
 let G:=fun s=>c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Q s) μ ν κ ε y
 MapsTo f Z U → (∀z∈Z,IsUnit (G 1 z).det) →
 ∃W:Opens (ℝ×E), (Icc (0:ℝ) 1)×ˢ(Z:Set E)⊆W ∧ (W:Set (ℝ×E))⊆(univ:Set ℝ)×ˢ(Z:Set E) ∧
 (∀i j:Ix4,ContDiffOn ℝ ∞ (fun t:ℝ×E=>G t.1 t.2 i j) W) ∧
 ∀t∈W,(G t.1 t.2).det<0 ∧ (G t.1 t.2).transpose=G t.1 t.2 ∧
  ∃L:E≃L[ℝ]E,∀u w,chartB (G t.1) t.2 u w=graphMinkowskiPair (L u) (L w):=by
 intro f G maps det₁
 let P:=fun (t:ℝ×E)=>originalSharpSpacetimeBookEight 0 0 (writtenOriginalSignedSharpBook g v a b ψ t)
 let B:=fun (s:ℝ)=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s)
 obtain ⟨W₀,we,inc,sd⟩:=c30rTod6_a_true_finite_positive_spacetime_page_with_its_actual_generator_and_potential_readings_produces_its_open_joint_parameter_room_of_original_canonical_metrics Q X U g v a b ψ readG push readP gs vs as_ bs ps fn
 have fs:ContDiff ℝ ∞ f:=(contDiff_const (c:=c30rTod5LiftArmScreen y)).add ((contDiff_const (c:=ε)).smul (both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1)
 let T:ℝ×E→ℝ×E:=fun q=>(q.1,f q.2)
 have ts:ContDiff ℝ ∞ T:=contDiff_fst.prodMk (fs.comp contDiff_snd)
 let W:Opens (ℝ×E):=⟨((univ:Set ℝ)×ˢ(Z:Set E))∩(T⁻¹'(W₀:Set (ℝ×E))),(isOpen_univ.prod Z.isOpen).inter (W₀.isOpen.preimage ts.continuous)⟩
 have I:(Icc (0:ℝ) 1)×ˢ(Z:Set E)⊆W:=fun q hq=>⟨⟨mem_univ _,hq.2⟩,inc ⟨hq.1,maps hq.2⟩⟩
 have rows(t:ℝ×E)(ut:t.2∈U):(P t) 1=c30rOriginalF H (X t.2):=by
   change originalSharpSpacetimeBookStationaryNorm (originalSharpSpacetimeReadingBook t.1 (g t.2) (v t.2) (a t.2) (b t.2) (ψ t.2))=_
   rw [readG t.2 ut,(readP t.2 ut).1,(readP t.2 ut).2.1,(readP t.2 ut).2.2]
   exact (the_sharp_metric_of_the_unchanged_original_stationary_generator_is_exactly_the_finite_physical_reading_book_on_every_actual_receiving_frame Q X t.2 (v t.2) (push t.2 ut) t.1 0 0).1
 let J:=normalizedRindlerShapeJacobian f
 have jd(i j:Ix4):ContDiff ℝ ∞ (fun q:ℝ×E=>J q.2 i j):=by
   have col:ContDiff ℝ ∞ (fun z:E=>fderiv ℝ f z (eAxis j)):=(fs.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
   exact (axisRead i).contDiff.comp (col.comp contDiff_snd)
 refine ⟨W,I,(fun _ h=>h.1),?_,?_⟩
 · intro i j w hw
   have wt:T w∈W₀:=hw.2
   have raw(k l:Ix4):ContDiffAt ℝ ∞ (fun q:ℝ×E=>B q.1 (f q.2) k l) w:=
    ((sd k l).contDiffAt (W₀.isOpen.mem_nhds wt)).comp w ts.contDiffAt
   change ContDiffWithinAt ℝ ∞ (fun q:ℝ×E=>ε⁻¹^2*(∑k:Ix4,(∑l:Ix4,J q.2 l i*B q.1 (f q.2) l k)*J q.2 k j)) W w
   exact (contDiffAt_const.mul (ContDiffAt.sum (fun k _=>(ContDiffAt.sum (fun l _=>(jd l i).contDiffAt.mul (raw l k))).mul (jd k j).contDiffAt))).contDiffWithinAt
 · intro t ht
   have uz:f t.2∈U:=maps ht.1.2
   have w₀:T t∈(W₀:Set (ℝ×E)):=ht.2
   rw [we] at w₀
   have rt:P (T t)∈actualSharpEightOpen:=w₀.2
   obtain ⟨q,d⟩:=firstFivePhysicalEndRowsControlTheActualParameter6 Q (X (f t.2)) t.1 (P (T t))
    rfl (rows _ uz) (readP _ uz).1 (readP _ uz).2.1 (readP _ uz).2.2 rt
   exact c30rTod6_one_genuine_undeformed_normalized_end_frame_remains_strictly_Lorentzian_at_every_regular_real_Ernst_parameter_of_the_same_original_spacetime
    Q X μ ν κ ε y t.2 (det₁ _ ht.1.2) t.1 q d

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_each_original_undeformed_positive_end_immersion_produces_one_open_joint_smooth_and_Lorentz_normalized_four_metric_room_containing_both_physical_endpoints
