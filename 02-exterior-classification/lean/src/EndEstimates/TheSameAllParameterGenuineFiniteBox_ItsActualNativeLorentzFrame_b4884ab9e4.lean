import C30RTod6TheTrueOrdinaryAndMixedCanonicalEndMetricsPayOneAndTheSameWallAndAllItsWeightedEllipticPricesForEveryPhysicalParameter
import C30RTod6TheTruePositiveRindlerFourMetricCreatesItsOwnOpenLorentzAndPositiveClockRoomAroundItsEntireClosedComparisonBox
import C30RSeatHorizontalLorentz

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford Tod3.Recovery
open TopologicalSpace
open scoped BigOperators Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- If the original norm f reached 1 (or exceeded it), the real physical
parameter (f−1)/(f+1) would make q=0. At that parameter the actual globally
defined, totalized tensor evaluates to zero. Nonvanishing of the whole true
family at the *same* material point therefore pays f<1 by itself. -/
theorem c30rTod6_the_actual_original_stationary_norm_is_strictly_below_one_at_any_point_where_its_entire_true_sharp_parameter_family_is_nonzero
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)(x:M)
 (nz:∀s∈Icc (0:ℝ) 1,∃u v:TVec x,c30rGlobalSharpTensor Q s x u v≠0):
 c30rOriginalF H x<1:=by
 by_contra! hf
 let f:=c30rOriginalF H x
 let s:=(f-1)/(f+1)
 have fp:0<f+1:=by change 0<c30rOriginalF H x+1;linarith
 have hs:s∈Icc (0:ℝ) 1:=by
  constructor
  · exact div_nonneg (sub_nonneg.mpr hf) fp.le
  · exact (div_le_iff₀ fp).mpr (by linarith)
 have den:1+s≠0:=by linarith [hs.1]
 have rat:(1-s)*f=1+s:=by dsimp only [s];field_simp [fp.ne'];ring
 have qz:sharpQ (c30rSourceLambda s) (c30rOriginalF H x)=0:=by
  change 1-((1-s)/(1+s))*f=0
  field_simp [den]
  linarith only [rat]
 have zz:c30rSharpFactor Q s x=0:=by
  simp [c30rSharpFactor,c30rGlobalL,qz,Real.zero_rpow (by norm_num : (-(2/3):ℝ)≠0)]
 obtain ⟨u,v,no⟩:=nz s hs
 apply no;rw [c30rGlobalSharpEval,zz,zero_mul]

private theorem c30r_these_four_actual_sharp_zoom_columns_read_exactly_the_same_canonical_tensor
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)(X:E→M)(μ ν κ ε:ℝ)(y:Ω)(z:E):
 let f:=fun w:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ w
 let G:=fun s=>c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Q s) μ ν κ ε y
 ∃J:E→L[ℝ]TVec (X (f z)),∀s:ℝ,∀i j:Ix4,
  G s z i j=c30rGlobalSharpTensor Q s (X (f z)) (J (eAxis i)) (J (eAxis j)):=by
 intro f G
 let D:=fderiv ℝ f z
 let A:=mfderiv NativeSpaceTimeModel STModel X (f z)
 let J:E→L[ℝ]TVec (X (f z)):=ε⁻¹ • (A.comp D)
 let P:=normalizedRindlerShapeJacobian f z
 refine ⟨J,?_⟩;intro s i j
 let h:=c30rGlobalSharpTensor Q s
 let raw:=restMassActualNativeSpacetimeTensorPull X h
 have eq:(P.transpose*raw (f z)*P) i j=h (X (f z)) (A (D (eAxis i))) (A (D (eAxis j))):=calc
  _=chartB raw (f z) (D (eAxis i)) (D (eAxis j)):=norm_frame_pull_reads_actual_cov raw (f z) (fun k=>D (eAxis k)) i j
  _=_:=actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings h X (f z) (D (eAxis i)) (D (eAxis j))
 change (ε⁻¹^2)*((P.transpose*raw (f z)*P) i j)=h (X (f z)) (ε⁻¹ • A (D (eAxis i))) (ε⁻¹ • A (D (eAxis j)))
 rw [eq]
 simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
 ring

/-- Takes real current fields, not an auxiliary stationary solution or a
guessed timelike frame. The column map need not be assumed bijective:
nondegeneracy of the true pulled tensor proves it. -/
theorem c30rTod6_the_nonzero_determinants_of_one_genuine_zoomed_end_pay_the_original_f_bound_and_its_four_true_native_Lorentz_columns_for_every_sharp_parameter
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)(X:E→M)(μ ν κ ε:ℝ)(y:Ω)(z:E):
 let f:=fun w:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ w
 let x:=X (f z)
 let G:=fun s=>c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Q s) μ ν κ ε y
 (∀s∈Icc (0:ℝ) 1,IsUnit (G s z).det)→
 c30rOriginalF H x<1 ∧ ∀s∈Icc (0:ℝ) 1,(G s z).transpose=G s z ∧
 ∃I:E≃L[ℝ]E,∀u v,chartB (G s) z u v=graphMinkowskiPair (I u) (I v):=by
 intro f x G dd
 obtain ⟨J,read⟩:=c30r_these_four_actual_sharp_zoom_columns_read_exactly_the_same_canonical_tensor Q X μ ν κ ε y z
 have entry(s:ℝ)(i j:Ix4):G s z i j=c30rGlobalSharpTensor Q s x (J (eAxis i)) (J (eAxis j)):=read s i j
 have good:c30rOriginalF H x<1:=by
  apply c30rTod6_the_actual_original_stationary_norm_is_strictly_below_one_at_any_point_where_its_entire_true_sharp_parameter_family_is_nonzero Q x
  intro s hs;by_contra! zero
  have no:G s z=0:=by ext i j;change G s z i j=0;exact (entry s i j).trans (zero _ _)
  simpa [no] using dd s hs
 refine ⟨good,?_⟩
 intro s hs
 obtain ⟨A,ar⟩:=c30rGlobalSharpNativeLorentzFrame Q s hs x good
 let S:E→L[ℝ]E:=A.toContinuousLinearMap.comp J
 have hi(i j:Ix4):G s z i j=graphMinkowskiPair (S (eAxis i)) (S (eAxis j)):=(read s i j).trans (ar _ _)
 have sy:(G s z).transpose=G s z:=by
  ext i j;change G s z j i=G s z i j;rw [hi,hi];simp only [graphMinkowskiPair,mul_comm]
 have hh(u v:E):chartB (G s) z u v=c30rGlobalSharpTensor Q s x (J u) (J v):=by
  rw [chartB_eval];simp_rw [entry s]
  conv_rhs => rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _;ring
 have all(u v:E):chartB (G s) z u v=graphMinkowskiPair (S u) (S v):=(hh u v).trans (ar _ _)
 have inj:Injective S:=by
  intro u v uv
  apply horizon_chartB_injective_of_det (G s) z (dd s hs)
  ext w;rw [all,all,uv]
 let I:E≃L[ℝ]E:=(LinearEquiv.ofBijective S.toLinearMap ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
 exact ⟨sy,I,all⟩

/-- Scope: all genuine positive events in the entire original rectangular
comparison box, at all its small radii. Its f<1 conclusion is on the original
physical solution, before selecting either the old or final maximal graph. -/
theorem c30rTod6_a_genuine_canonical_weighted_end_box_has_original_Killing_norm_below_one_everywhere_and_own_Lorentz_frames_on_the_same_actual_window
 (H:ClassificationInput (M:=M) (S:=S))(Q:ActualNormalizedErnstPotentials H)(X:E→M)(g:ℝ→Cov2)(O:Opens E)(κ μ ν:ℝ)(y:Ω)(B:ℝ)
 (done:c30rTod6TrueCanonicalFamilyHasItsFixedPhysicalWeightedEndBox H Q X g O κ μ ν y B):
 let cr:=(2*κ)⁻¹
 let R:=1+(2*B+2)/cr
 ∃ca>0,let A:=1+(2*B+2)/ca
 ∃d>0,∃a b C L:ℝ,0<R ∧ 0<A ∧ 0≤a ∧ 0≤b ∧ 0≤C ∧ 0<L ∧
 let φ:=c30rTod5TrueRectangularLogWallClock cr ca (B+1)
 ∀ε∈Ioc (0:ℝ) d,let f:=fun z:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z
 ∀z∈c30rTod5ClosedRectangularPhysicalComparisonBox B R A,
  X (f z)∈H.outside ∧ c30rOriginalF H (X (f z))<1 ∧
  ∀s∈Icc (0:ℝ) 1,let G:=c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Q s) μ ν κ ε y
  C30RLead14OriginalWeightedReserve G φ z a b C L ∧ IsUnit (G z).det ∧ (G z).transpose=G z ∧
  ∃F:E≃L[ℝ]E,∀u v,chartB G z u v=graphMinkowskiPair (F u) (F v):=by
 obtain ⟨ca,cp,d,dp,a,b,C,L,rp,ap,a0,b0,c0,lp,raw⟩:=done
 refine ⟨ca,cp,d,dp,a,b,C,L,rp,ap,a0,b0,c0,lp,?_⟩
 intro φ ε he f z hz
 obtain ⟨_,inside,dom,tab⟩:=raw ε he
 have det(s:ℝ)(hs:s∈Icc (0:ℝ) 1):IsUnit (c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Q s) μ ν κ ε y z).det:=
  ((tab s hs).2 z hz).1
 obtain ⟨F,frame⟩:=c30rTod6_the_nonzero_determinants_of_one_genuine_zoomed_end_pay_the_original_f_bound_and_its_four_true_native_Lorentz_columns_for_every_sharp_parameter Q X μ ν κ ε y z det
 exact ⟨dom z (inside hz),F,fun s hs=>⟨((tab s hs).2 z hz).2,det s hs,(frame s hs).1,(frame s hs).2⟩⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_original_stationary_norm_is_strictly_below_one_at_any_point_where_its_entire_true_sharp_parameter_family_is_nonzero
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_nonzero_determinants_of_one_genuine_zoomed_end_pay_the_original_f_bound_and_its_four_true_native_Lorentz_columns_for_every_sharp_parameter
#print axioms EMClassification.C30RSeatEnds.c30rTod6_a_genuine_canonical_weighted_end_box_has_original_Killing_norm_below_one_everywhere_and_own_Lorentz_frames_on_the_same_actual_window
