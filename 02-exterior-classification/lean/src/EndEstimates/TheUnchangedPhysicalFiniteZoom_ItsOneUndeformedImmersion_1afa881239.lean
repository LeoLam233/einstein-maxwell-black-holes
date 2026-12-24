import C30RTod6TheSameAllParameterGenuineFiniteBoxForcesTheOriginalKillingNormStrictlyBelowOneAndItsActualNativeLorentzFrame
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

theorem c30rTod6_the_four_unchanged_physical_zoom_columns_are_read_from_the_original_spacetime_before_any_choice_of_Ernst_parameter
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

private theorem allTruePhysicalRankPairs6 {H:ClassificationInput (M:=M) (S:=S)}(Q : ActualNormalizedErnstPotentials H) (s:ℝ) 
    (x:M) (hq:sharpQ (c30rSourceLambda s) (c30rOriginalF H x)≠0) (v w:TVec x) :
    c30rGlobalSharpTensor Q s x v w=c30rSharpFactor Q s x * H.g x (c30rNativeFiberRank H s x v) (c30rNativeFiberRank H s x w) := by
  let T:=H.T x
  let f:=c30rOriginalF H x
  let l:=c30rSourceLambda s
  let q:=sharpQ l f
  have q0:q≠0:=hq
  have pair : H.g x v T=H.g x T v := actualMetric_symmetry H.g H.lorentz x v T
  have tt : H.g x T T= -f:= by simp [f,c30rOriginalF,T]
  rw [c30rGlobalSharpEval,c30rNativeRankRead,c30rNativeRankRead]
  congr 1
  change H.g x v w-(sharpC l f/q^2)*(H.g x T v*H.g x T w)=H.g x (v-(l/q*H.g x T v) • T) (w-(l/q*H.g x T w) • T)
  simp only [map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,pair,tt]
  have ff : l*(2-l*f)=2*l*q+l^2*f := by dsimp [q,sharpQ];ring
  unfold sharpC
  rw [ff]
  field_simp [q0]
  ring

private theorem allTruePhysicalRankInverses6 {H:ClassificationInput (M:=M) (S:=S)} (s:ℝ) 
    (x:M) (hq:sharpQ (c30rSourceLambda s) (c30rOriginalF H x)≠0) (v:TVec x) :
    c30rNativeRankUndo H s x (c30rNativeFiberRank H s x v)=v ∧
      c30rNativeFiberRank H s x (c30rNativeRankUndo H s x v)=v := by
  let T:=H.T x
  let ξ:=H.g x T
  let l:=c30rSourceLambda s
  let q:=sharpQ l (c30rOriginalF H x)
  have q0:q≠0:=hq
  have form:q=1+l*ξ T:= by change 1-l*(-H.g x T T)=_;ring
  have c (u:TVec x) : c30rNativeFiberRank H s x u=u-(l/q*ξ u) • T:=c30rNativeRankRead s x u
  have b (u:TVec x) : c30rNativeRankUndo H s x u=u+(l*ξ u) • T := by
    change u+(l • (ξ u • T))=_ ;rw [smul_smul]
  constructor
  · rw [b,c,map_sub,map_smul,smul_eq_mul]
    have numEq : l*(ξ v-l/q*ξ v*ξ T)=l/q*ξ v := by field_simp [q0];rw [form];ring
    rw [numEq,sub_add_cancel]
  · rw [c,b,map_add,map_smul,smul_eq_mul]
    have numEq : l/q*(ξ v+l*ξ v*ξ T)=l*ξ v := by field_simp [q0];rw [form];ring
    rw [numEq,add_sub_cancel_right]


private theorem actualMetricWithItsOwnMinkowskiFrameHasNegativeDet6
 (G:Cov2)(z:E)(I:E≃L[ℝ]E)(read:∀a b,chartB G z a b=graphMinkowskiPair (I a) (I b)):
 (G z).det<0:=by
 let δ(i:Ix4):ℝ:=if i=0 then -1 else 1
 let B:Cov2:=fun _=>Matrix.diagonal δ
 have neg:(B z).det<0:=by
   change (Matrix.diagonal δ).det<0
   rw [Matrix.det_diagonal,Fin.prod_univ_succ]
   simp [δ]
 have eq:G z=(fluxTransferMatrix I.toContinuousLinearMap).transpose*B z*fluxTransferMatrix I.toContinuousLinearMap:=by
   ext i j
   rw [fluxTransferMatrix_pair,←chartB_axes G z i j,read,chartB_eval]
   simp only [B,Matrix.diagonal_apply,ite_mul,zero_mul]
   change -(I (eAxis i) 0*I (eAxis j) 0)+(∑l:Ix3,I (eAxis i) l.succ*I (eAxis j) l.succ)=_
   simp [δ,Fin.sum_univ_succ]
 rw [eq]
 apply lorentzMetric_det_negative _ _ neg
 rw [fluxTransferMatrix_det]
 exact I.toLinearEquiv.isUnit_det'.ne_zero

private theorem actualMinkowskiPairIsSymmetric6 (a b:E):graphMinkowskiPair a b=graphMinkowskiPair b a:=by
 change -(a 0*b 0)+∑i:Ix3,a i.succ*b i.succ= -(b 0*a 0)+∑i:Ix3,b i.succ*a i.succ
 rw [mul_comm (a 0) (b 0)]
 congr 1
 exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)

/-- One untransformed physical four-metric suffices to prove the same zoom
has four real Lorentz legs and strict negative determinant at every regular
real Ernst parameter. No separate family of determinant tests or chosen
Lorentz frames for graph observers is assumed. -/
theorem c30rTod6_one_genuine_undeformed_normalized_end_frame_remains_strictly_Lorentzian_at_every_regular_real_Ernst_parameter_of_the_same_original_spacetime
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)(X:E→M)
 (μ ν κ ε:ℝ)(y:Ω)(z:E):
 let f:=fun u:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ u
 let x:=X (f z)
 let G:=fun s=>c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Q s) μ ν κ ε y
 IsUnit (G 1 z).det→
 ∀s:ℝ,sharpQ (c30rSourceLambda s) (c30rOriginalF H x)≠0→0<c30rSharpFactor Q s x→
 (G s z).det<0 ∧ (G s z).transpose=G s z ∧
 ∃I:E≃L[ℝ]E,∀a b,chartB (G s) z a b=graphMinkowskiPair (I a) (I b):=by
 intro f x G dd
 obtain ⟨J,read⟩:=c30rTod6_the_four_unchanged_physical_zoom_columns_are_read_from_the_original_spacetime_before_any_choice_of_Ernst_parameter Q X μ ν κ ε y z
 have actual(s:ℝ)(a b:E):chartB (G s) z a b=c30rGlobalSharpTensor Q s x (J a) (J b):=by
   have entry(i j:Ix4):G s z i j=c30rGlobalSharpTensor Q s x (J (eAxis i)) (J (eAxis j)):=read s i j
   rw [chartB_eval];simp_rw [entry]
   conv_rhs => rw [←sum_smul_eAxis a,←sum_smul_eAxis b]
   simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
   rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro k _;ring
 obtain ⟨L,original⟩:=H.lorentz x
 let J₀:=L.toContinuousLinearMap.comp J
 have inj:Injective J₀:=by
   intro a b h
   have eq:J a=J b:=L.injective h
   apply horizon_chartB_injective_of_det (G 1) z dd
   ext w;rw [actual,actual,eq]
 let J₁:E≃L[ℝ]E:=(LinearEquiv.ofBijective J₀.toLinearMap ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
 let J₂:E≃L[ℝ]TVec x:=J₁.trans L.symm
 have jj(a:E):J₂ a=J a:=by change L.symm (L (J a))=J a;exact L.symm_apply_apply _
 intro s hq hp
 let P:TVec x≃L[ℝ]TVec x:=ContinuousLinearEquiv.equivOfInverse (c30rNativeFiberRank H s x) (c30rNativeRankUndo H s x)
   (fun v=>(allTruePhysicalRankInverses6 s x hq v).1) (fun v=>(allTruePhysicalRankInverses6 s x hq v).2)
 let r:=Real.sqrt (c30rSharpFactor Q s x)
 have rp:r≠0:=(Real.sqrt_pos.mpr hp).ne'
 let I:=J₂.trans (P.trans (L.trans (c30rAmbientDilation r rp)))
 have raw(a:E)(i:Ix4):I a i=r*L (c30rNativeFiberRank H s x (J a)) i:=by
   change r*L (c30rNativeFiberRank H s x (J₂ a)) i=_
   rw [jj]
 let C:=fun a=>L (c30rNativeFiberRank H s x (J a))
 have pair(a b:E):chartB (G s) z a b=graphMinkowskiPair (I a) (I b):=by
   rw [actual,allTruePhysicalRankPairs6 Q s x hq,original]
   change c30rSharpFactor Q s x*(-(C a 0*C b 0)+∑i:Ix3,C a i.succ*C b i.succ)=
     -(I a 0*I b 0)+∑i:Ix3,I a i.succ*I b i.succ
   have sq:r*r=c30rSharpFactor Q s x:=by simpa only [r,←pow_two] using Real.sq_sqrt hp.le
   have each(i:Ix4):c30rSharpFactor Q s x*(C a i*C b i)=I a i*I b i:=by rw [raw,raw,←sq];change _=r*(C a i)*(r*(C b i));ring
   rw [mul_add,mul_neg,Finset.mul_sum];simp only [each]
 have sym:(G s z).transpose=G s z:=by
   ext i j
   change G s z j i=G s z i j
   rw [←chartB_axes (G s) z j i,←chartB_axes (G s) z i j,pair,pair]
   exact actualMinkowskiPairIsSymmetric6 (I (eAxis j)) (I (eAxis i))
 exact ⟨actualMetricWithItsOwnMinkowskiFrameHasNegativeDet6 (G s) z I pair,sym,I,pair⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_one_genuine_undeformed_normalized_end_frame_remains_strictly_Lorentzian_at_every_regular_real_Ernst_parameter_of_the_same_original_spacetime
