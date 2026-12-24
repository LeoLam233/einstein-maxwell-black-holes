import C30RSeatEndsTheEntirePhysicalErnstDeformationOnOneSignedNondegenerateMaterialRoomHasOneCommonTruePositiveDenominatorAndASmoothSignedMetricAcrossItsTwoNormalAxesR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.Recovery Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (Fin 8→ℝ)
local notation "Book" => (OriginalSharpSpacetimeReadingIndex→ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- The strict physical f<1 condition suffices on a true uncut page;
a new f≤1/2 collar shrink would lose unnecessarily many real events. -/
theorem c30rTod6_the_original_Ernst_eight_readings_remain_in_their_open_smooth_chamber_at_every_closed_parameter_under_the_actual_strict_stationary_norm
 (p:Y)(s:p 0∈Icc (0:ℝ) 1)(f:p 1<1):p∈actualSharpEightOpen:=by
 have den:0<1+p 0:=by linarith only [s.1]
 let l:=actualSharpEightLambda p
 have l0:0≤l:=div_nonneg (sub_nonneg.mpr s.2) den.le
 have l1:l≤1:=(div_le_one den).mpr (by linarith only [s.1])
 have q:0<actualSharpEightQ p:=by
   change 0<1-l*p 1
   by_cases h:0≤p 1
   · have z:l*p 1≤1*p 1:=mul_le_mul_of_nonneg_right l1 h
     linarith only [z,f]
   · have z:l*p 1≤0:=mul_nonpos_of_nonneg_of_nonpos l0 (le_of_not_ge h)
     linarith only [z]
 let u:=(1-p 1+(p 2)^2+(p 3)^2)/2
 have up:0<u:=by dsimp only [u];nlinarith only [f,sq_nonneg (p 2),sq_nonneg (p 3)]
 have mix:0<u+p 0*(1-u):=by
   rw [show u+p 0*(1-u)=p 0+(1-p 0)*u by ring]
   rcases lt_or_eq_of_le s.2 with h|h
   · exact add_pos_of_nonneg_of_pos s.1 (mul_pos (sub_pos.mpr h) up)
   · rw [h];norm_num
 exact ⟨den,q,add_pos_of_pos_of_nonneg (sq_pos_of_pos mix) (sq_nonneg _)⟩


private theorem actualEightChamberRetainsFiveUnchangedSlots6 (p q:Y)
 (h0:p 0=q 0)(h1:p 1=q 1)(h2:p 2=q 2)(h3:p 3=q 3)(h4:p 4=q 4)
 (hq:q∈actualSharpEightOpen):p∈actualSharpEightOpen:=by
 obtain ⟨hp,hden,hdis⟩:=hq
 have l:actualSharpEightLambda p=actualSharpEightLambda q:=by unfold actualSharpEightLambda;rw [h0]
 have d:actualSharpEightQ p=actualSharpEightQ q:=by unfold actualSharpEightQ;rw [l,h1]
 have a:actualSharpEightD p=actualSharpEightD q:=by unfold actualSharpEightD;rw [h0,h1,h2,h3,h4]
 refine ⟨?_,?_,?_⟩
 · rw [h0];exact hp
 · rw [d];exact hden
 · rw [a];exact hdis

private theorem lastThreeSlotsDoNotChangeTheActualEightChamber6
 (a b c d e u v w u' v' w':ℝ)
 (hb:(![a,b,c,d,e,u,v,w] : Y)∈actualSharpEightOpen):
 (![a,b,c,d,e,u',v',w'] : Y)∈actualSharpEightOpen:=by
 refine actualEightChamberRetainsFiveUnchangedSlots6 (![a,b,c,d,e,u',v',w'] : Y) (![a,b,c,d,e,u,v,w] : Y) ?_ ?_ ?_ ?_ ?_ hb <;> simp

private theorem actualAllEightChambersIgnoreTheChosenMatrixRow6
 (B:Book)(i j:Ix4)(hb:originalSharpSpacetimeBookEight 0 0 B∈actualSharpEightOpen):
 originalSharpSpacetimeBookEight i j B∈actualSharpEightOpen:=
 lastThreeSlotsDoNotChangeTheActualEightChamber6 (B none) (originalSharpSpacetimeBookStationaryNorm B)
  (B (some (.inr (.inr 0)))) (B (some (.inr (.inr 1)))) (B (some (.inr (.inr 2))))
  (B (some (.inl (0,0)))) (originalSharpSpacetimeBookStationaryRow B 0) (originalSharpSpacetimeBookStationaryRow B 0)
  (B (some (.inl (i,j)))) (originalSharpSpacetimeBookStationaryRow B i) (originalSharpSpacetimeBookStationaryRow B j) hb

private theorem actualLocalFiniteErnstValueAndNorm6
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)(X:E→M)
 (s:ℝ)(z v:E)(g:Matrix Ix4 Ix4 ℝ)(a b ψ:ℝ)(i j:Ix4)
 (hg:g=restMassActualNativeSpacetimeTensorPull X H.g z)
 (pv:mfderiv STModel STModel X z v=H.T (X z))
 (ha:a=Q.a (X z))(hb:b=Q.b (X z))(hp:ψ=Q.ψ (X z)):
 let k:=originalSharpSpacetimeReadingBook s g v a b ψ
 originalSharpSpacetimeBookStationaryNorm k=c30rOriginalF H (X z) ∧
 restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s) z i j=
  actualSharpEightValue (originalSharpSpacetimeBookEight i j k):=by
 subst g;subst a;subst b;subst ψ
 exact the_sharp_metric_of_the_unchanged_original_stationary_generator_is_exactly_the_finite_physical_reading_book_on_every_actual_receiving_frame Q X z v pv s i j

private theorem allEightCoordinateBooksAreSmoothOnTheirOriginalPage6
 (U:Opens E)(g:Cov2)(v:E→E)(a b ψ:E→ℝ)
 (gs:∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>g z i j) U)(vs:ContDiffOn ℝ ∞ v U)
 (as_:ContDiffOn ℝ ∞ a U)(bs:ContDiffOn ℝ ∞ b U)(ps:ContDiffOn ℝ ∞ ψ U):
 ContDiffOn ℝ ∞ (writtenOriginalSignedSharpBook g v a b ψ) ((Set.univ:Set ℝ)×ˢ(U:Set E)):=by
 let E₀:=(Set.univ:Set ℝ)×ˢ(U:Set E)
 have rt:MapsTo (Prod.snd:ℝ×E→E) E₀ U:=fun _ hz=>hz.2
 apply contDiffOn_pi.mpr
 intro n
 rcases n with _|n
 · exact contDiff_fst.contDiffOn
 rcases n with ij|n
 · exact (gs ij.1 ij.2).comp contDiff_snd.contDiffOn rt
 rcases n with i|i
 · exact (axisRead i).contDiff.contDiffOn.comp (vs.comp contDiff_snd.contDiffOn rt) (mapsTo_univ _ _)
 · fin_cases i <;>first | exact as_.comp contDiff_snd.contDiffOn rt | exact bs.comp contDiff_snd.contDiffOn rt | exact ps.comp contDiff_snd.contDiffOn rt

private theorem actualCoordinateErnstChamberFromSmoothReadings6
 (U:Opens E)(K:ℝ×E→Book)(H:ℝ×E→Ix4→Ix4→ℝ)
 (sk:ContDiffOn ℝ ∞ K ((Set.univ:Set ℝ)×ˢ(U:Set E)))
 (time:∀q:ℝ×E,(originalSharpSpacetimeBookEight 0 0 (K q)) 0=q.1)
 (f:∀q:ℝ×E,q.2∈U→ originalSharpSpacetimeBookStationaryNorm (K q)<1)
 (read:∀q:ℝ×E,q.2∈U→∀i j:Ix4,H q i j=actualSharpEightValue (originalSharpSpacetimeBookEight i j (K q))):
 let P:=fun (i j:Ix4)(q:ℝ×E)=>originalSharpSpacetimeBookEight i j (K q)
 ∃W:Opens (ℝ×E),(W:Set (ℝ×E))=((Set.univ:Set ℝ)×ˢ(U:Set E))∩((P 0 0)⁻¹'actualSharpEightOpen) ∧
 (Icc (0:ℝ) 1)×ˢ(U:Set E)⊆W ∧ ∀i j:Ix4,ContDiffOn ℝ ∞ (fun q:ℝ×E=>H q i j) W:=by
 intro P
 let E₀:=(Set.univ:Set ℝ)×ˢ(U:Set E)
 have se(i j:Ix4):ContDiffOn ℝ ∞ (P i j) E₀:=
   ((the_original_physical_metric_row_and_norm_are_smooth_finite_functions_of_all_the_actual_stationary_and_metric_slots i j).2).comp_contDiffOn sk
 obtain ⟨open8,sc,_⟩:=actual_sharp_eight_physical_readings_are_smooth_on_their_true_positive_parameter_room
 let W:Opens (ℝ×E):=⟨E₀∩((P 0 0)⁻¹'actualSharpEightOpen),(se 0 0).continuousOn.isOpen_inter_preimage (isOpen_univ.prod U.isOpen) open8⟩
 have fit(i j:Ix4)(q:ℝ×E)(hq:q∈W):P i j q∈actualSharpEightOpen:=
   actualAllEightChambersIgnoreTheChosenMatrixRow6 (K q) i j hq.2
 refine ⟨W,rfl,?_,?_⟩
 · intro q hq
   have tp:(P 0 0 q) 0=q.1:=time q
   refine ⟨⟨mem_univ _,hq.2⟩,c30rTod6_the_original_Ernst_eight_readings_remain_in_their_open_smooth_chamber_at_every_closed_parameter_under_the_actual_strict_stationary_norm (P 0 0 q) (tp.symm ▸ hq.1) (f q hq.2)⟩
 · intro i j
   have ss:ContDiffOn ℝ ∞ (actualSharpEightValue∘P i j) W:=sc.comp ((se i j).mono (fun _ h=>h.1)) (fit i j)
   exact ss.congr fun q hq=>read q hq.1.2 i j

/-- Build the actual OPEN joint spacetime/parameter chamber seen by a finite
endpoint. Equality is with the original pullback for EVERY admitted numerical
parameter, including an honest neighborhood of 0 and 1, not just a relative
smoothness statement on the physical closed interval. The metric, generator
and Ernst fields are taken in the original positive writer X. -/
theorem c30rTod6_a_true_finite_positive_spacetime_page_with_its_actual_generator_and_potential_readings_produces_its_open_joint_parameter_room_of_original_canonical_metrics
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)(X:E→M)
 (U:Opens E)(g:Cov2)(v:E→E)(a b ψ:E→ℝ)
 (readG:∀z∈U,g z=restMassActualNativeSpacetimeTensorPull X H.g z)
 (push:∀z∈U,mfderiv STModel STModel X z (v z)=H.T (X z))
 (readP:∀z∈U,a z=Q.a (X z) ∧ b z=Q.b (X z) ∧ ψ z=Q.ψ (X z))
 (gs:∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>g z i j) U)(vs:ContDiffOn ℝ ∞ v U)
 (as_:ContDiffOn ℝ ∞ a U)(bs:ContDiffOn ℝ ∞ b U)(ps:ContDiffOn ℝ ∞ ψ U)
 (f:∀z∈U,c30rOriginalF H (X z)<1):
 let P:=fun (i j:Ix4)(q:ℝ×E)=>originalSharpSpacetimeBookEight i j (writtenOriginalSignedSharpBook g v a b ψ q)
 ∃W:Opens (ℝ×E),(W:Set (ℝ×E))=((Set.univ:Set ℝ)×ˢ(U:Set E))∩((P 0 0)⁻¹'actualSharpEightOpen) ∧
 (Icc (0:ℝ) 1)×ˢ(U:Set E)⊆W ∧
 ∀i j:Ix4,ContDiffOn ℝ ∞ (fun q:ℝ×E=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q q.1) q.2 i j) W:=by
 intro P
 let K:=writtenOriginalSignedSharpBook g v a b ψ
 let G':ℝ×E→Ix4→Ix4→ℝ:=fun q i j=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q q.1) q.2 i j
 have rr(q:ℝ×E)(hz:q.2∈U)(i j:Ix4):
  originalSharpSpacetimeBookStationaryNorm (K q)=c30rOriginalF H (X q.2) ∧
  G' q i j=actualSharpEightValue (originalSharpSpacetimeBookEight i j (K q)):=
   actualLocalFiniteErnstValueAndNorm6 Q X q.1 q.2 (v q.2) (g q.2) (a q.2) (b q.2) (ψ q.2) i j
    (readG q.2 hz) (push q.2 hz) (readP q.2 hz).1 (readP q.2 hz).2.1 (readP q.2 hz).2.2
 exact actualCoordinateErnstChamberFromSmoothReadings6 U K G'
  (allEightCoordinateBooksAreSmoothOnTheirOriginalPage6 U g v a b ψ gs vs as_ bs ps)
  (fun _=>rfl) (fun q hz=>(rr q hz 0 0).1.trans_lt (f q.2 hz)) (fun q hz i j=>(rr q hz i j).2)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_Ernst_eight_readings_remain_in_their_open_smooth_chamber_at_every_closed_parameter_under_the_actual_strict_stationary_norm
#print axioms EMClassification.C30RSeatEnds.c30rTod6_a_true_finite_positive_spacetime_page_with_its_actual_generator_and_potential_readings_produces_its_open_joint_parameter_room_of_original_canonical_metrics
