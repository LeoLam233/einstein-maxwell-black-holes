import C30RTod6ThePhysicalUnitObserverOnEachTruePositiveComparisonSphereEqualsTheOriginalFillingNormalUpToItsActualTimeHandFromItsThreeTangentSlotsAlone

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap ClassificationInput C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinEnd Tod3.SpinWeak Tod3.RestHarmonic Tod3.StationaryRicci Tod3.Recovery
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}

private theorem c30rTod5_two_base_unit_normals_to_one_actual_three_plane_agree_up_to_their_physical_hand
 (B:ChartBilinear)(V₀:Ix3→E)(n m:E)(sym:B n m=B m n)
 (pos:∀b:Tangent,b≠0→0<spinPhysicalQuadratic (actualNativeFiniteFaceGram B V₀) b)
 (no:∀i,B n (V₀ i)=0)(nu:B n n= -1)(mo:∀i,B m (V₀ i)=0)(mu:B m m= -1):
 m=n ∨ m= -n:=by
 by_cases h:B m n≤0
 · left
   apply c30rTod6_any_two_future_unit_normals_to_the_same_actual_spacelike_three_plane_are_the_same_vector B V₀ (n+m) n m pos no nu _ mo mu _
   · rw [map_add,nu,sym];linarith only [h]
   · rw [map_add,mu];linarith only [h]
 · right
   have hp:0<B m n:=lt_of_not_ge h
   have same:-m=n:=by
     refine c30rTod6_any_two_future_unit_normals_to_the_same_actual_spacelike_three_plane_are_the_same_vector B V₀ (n-m) n (-m) pos no nu ?_ ?_ ?_ ?_
     · rw [map_sub,nu,sym];linarith only [hp]
     · intro i;simp only [map_neg,ContinuousLinearMap.neg_apply,mo,neg_zero]
     · simp only [map_neg,ContinuousLinearMap.neg_apply,neg_neg,mu]
     · simp only [map_neg,ContinuousLinearMap.neg_apply,map_sub,mu];linarith only [hp]
   exact neg_eq_iff_eq_neg.mp same

private theorem c30rTod5_the_actual_comparison_base_is_symmetric_in_its_physical_fiber
 (Q:ActualNormalizedErnstPotentials H)(s:ℝ)(y:M)(u v:TVec y):
 c30rGlobalBaseTensor Q s y u v=c30rGlobalBaseTensor Q s y v u:=by
 simp only [c30rGlobalBaseTensor,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
   ContinuousLinearMap.smulRight_apply,smul_eq_mul]
 have orig:H.g y u v=H.g y v u:=by
   obtain ⟨A,fr⟩:=H.lorentz y
   rw [fr u v,fr v u];simp only [mul_comm]
 rw [orig,mul_comm (H.g y (H.T y) u) (H.g y (H.T y) v)]

set_option maxHeartbeats 0 in
/-- The comparison base lapse can use the stationary native unit
normal or the time-mixed fixed-alpha one, with either physical sign.
The metric tensor, stationary field and three graph columns all live
at the one event, and no Rindler coordinates or auxiliary normal
are needed for this identification. -/
theorem c30rTod5_every_true_base_unit_normal_to_the_same_fixed_alpha_physical_graph_reads_the_same_absolute_lapse_in_its_original_sharp_metric
 (Q:ActualNormalizedErnstPotentials H)(s:ℝ)(X:E→M)(w:V→ℝ)(x:V)(dx:DifferentiableAt ℝ w x)(T:E):
 let j:=actualGraphTiltedRepackImmersion w
 let z:=j x
 let y:=X z
 let J:=mfderiv NativeSpaceTimeModel STModel X z
 let G:=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s)
 let P:=actualGraphVerticalPhysicalSlope w
 let N:=stationaryGraphNormalCoord G P z
 0<c30rGlobalL Q s y→(G z).transpose=G z→IsUnit (G z).det→
 (∃A:E≃L[ℝ]E,∀u v,chartB G z u v=graphMinkowskiPair (A u) (A v))→
 0<stationaryGraphPressure G P z→J T=H.T y→
 ∀m:TVec y,c30rGlobalBaseTensor Q s y m m= -1→
 (∀v:V,c30rGlobalBaseTensor Q s y m (J (fderiv ℝ j x v))=0)→
  |c30rGlobalBaseTensor Q s y m (H.T y)|=(c30rGlobalL Q s y)^(1/3:ℝ)*|chartB G z N T|:=by
 intro j z y J G P N lp sy nd geom press field m mu mo
 let h:=c30rGlobalBaseTensor Q s y
 let sharp:=c30rGlobalSharpTensor Q s y
 let D:=fderiv ℝ j x
 let col:=fun i:Ix3=>J (D (endUnitAxis i))
 let n:TVec y:=(c30rGlobalL Q s y)^(-(1/3):ℝ) • J N
 obtain ⟨su,_,so⟩:=c30rTod5_the_exact_written_normal_of_every_actual_positive_graph_pressure_is_unit_future_and_orthogonal_to_the_same_graph G w x dx sy nd press
 have pull(u v:E):chartB G z u v=sharp (J u) (J v):=
  actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings
    (c30rGlobalSharpTensor Q s) X z u v
 have realunit:sharp (J N) (J N)= -1:=(pull N N).symm.trans su
 obtain ⟨nu,no,_,lapse⟩:=c30rTod6_at_a_true_material_event_the_actual_base_unit_normal_is_the_conformally_rescaled_sharp_normal_and_reads_the_same_physical_lapse Q s y (J N) lp realunit
 have north(i:Ix3):h n (col i)=0:=no (col i) ((pull N (D (endUnitAxis i))).symm.trans (so _))
 obtain ⟨A,frame⟩:=geom
 have pos(b:Tangent)(bn:b≠0):0<spinPhysicalQuadratic (actualNativeFiniteFaceGram h col) b:=by
   let v:V:=WithLp.toLp 2 b
   have vn:v≠0:=by intro eq;apply bn;funext i;exact congrArg (fun u:V=>u i) eq
   have dl:D v=actualAxisRepack.symm (fderiv ℝ w x v,v):=actualGraph_same_tilted_repack_immersion_true_differential w x v dx
   have dn:D v≠0:=by
     intro eq
     have r:actualAxisRepack.symm (fderiv ℝ w x v,v)=actualAxisRepack.symm (0,0):=by
       rw [←dl,eq];exact actualAxisRepack.symm.map_zero.symm
     exact vn (congrArg Prod.snd (actualAxisRepack.symm.injective r))
   have form:=actualGraph_minkowski_orthogonal_to_unit_timelike_positive (A N) (A (D v))
     ((frame _ _).symm.trans su) ((frame _ _).symm.trans (so v))
     (fun e=>dn (A.injective (e.trans A.map_zero.symm)))
   have trueSq:0<sharp (J (D v)) (J (D v)):=by rw [←pull,frame];exact form
   have base:0<h (J (D v)) (J (D v)):=by
     have compare:sharp (J (D v)) (J (D v))=(c30rGlobalL Q s y)^(-(2/3):ℝ)*h (J (D v)) (J (D v)):=by
       change c30rGlobalSharpTensor Q s y _ _=_;rw [c30rGlobalSharpIsSameBaseConformal];rfl
     rw [compare] at trueSq
     exact pos_of_mul_pos_right trueSq (Real.rpow_pos_of_pos lp _).le
   have sum:(∑i:Ix3,b i • col i)=J (D v):=by
     conv_rhs => rw [←sum_smul_endUnitAxis v]
     simp only [map_sum,map_smul];rfl
   have gram:h (∑i:Ix3,b i • col i) (∑i:Ix3,b i • col i)=spinPhysicalQuadratic (actualNativeFiniteFaceGram h col) b:=by
     unfold spinPhysicalQuadratic
     simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
     conv_lhs => rw [Finset.sum_comm]
     apply Finset.sum_congr rfl;intro i _
     apply Finset.sum_congr rfl;intro j _
     change b j*(b i*h (col i) (col j))=h (col i) (col j)*b i*b j
     ring
   exact base.trans_eq (by simpa only [sum] using gram)
 have physical:|h n (H.T y)|=(c30rGlobalL Q s y)^(1/3:ℝ)*|chartB G z N T|:=by
   have l: -h n (H.T y)=(c30rGlobalL Q s y)^(1/3:ℝ)*(-sharp (J N) (H.T y)):=lapse
   rw [←field,←pull] at l
   have e:=congrArg abs l
   rw [abs_neg,abs_mul,abs_of_nonneg (Real.rpow_nonneg lp.le _),abs_neg] at e
   rwa [field] at e
 rcases c30rTod5_two_base_unit_normals_to_one_actual_three_plane_agree_up_to_their_physical_hand h col n m
   (c30rTod5_the_actual_comparison_base_is_symmetric_in_its_physical_fiber Q s y n m) pos north nu
   (fun i=>mo (endUnitAxis i)) mu with eq|eq
 · rw [eq];exact physical
 · rw [eq]
   change |h (-n) (H.T y)|=_
   rw [map_neg,ContinuousLinearMap.neg_apply,abs_neg]
   exact physical

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_true_base_unit_normal_to_the_same_fixed_alpha_physical_graph_reads_the_same_absolute_lapse_in_its_original_sharp_metric
