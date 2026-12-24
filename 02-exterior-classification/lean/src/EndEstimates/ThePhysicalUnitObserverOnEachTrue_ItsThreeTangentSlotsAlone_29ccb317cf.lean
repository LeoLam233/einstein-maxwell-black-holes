import C30RTod6AtOneTrueFixedPositiveRadiusEveryNormalizedFillingGraphInheritsTheUniformReflectedLimitLapseFromPhysicalFirstJetExtraction
import C30RTod6TheChosenPhysicalFutureUnitNormalOfAnActualSectionEqualsAnyOtherWithThoseSameThreeTangentColumns
import C30RTod6TheOnePuncturedComparisonLimitInEveryTrueSharpMetricReadsItsOwnRegularGradientAndPressureFromTheTimeAnglesOfTheOriginalRecedingFillings

namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix ContinuousLinearMap ClassificationInput Tod4
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinEnd Tod3.SpinWeak Tod3.RestHarmonic Tod3.StationaryRicci
open scoped Topology BigOperators Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}

private theorem tod6_two_actual_normals_to_one_spacelike_three_plane_have_no_other_physical_choice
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

private theorem tod6_the_base_metric_at_the_actual_exterior_has_the_original_symmetric_hand
 (Q:ActualNormalizedErnstPotentials H)(s:ℝ)(y:M)(u v:TVec y):
 c30rGlobalBaseTensor Q s y u v=c30rGlobalBaseTensor Q s y v u:=by
 simp only [c30rGlobalBaseTensor,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
   ContinuousLinearMap.smulRight_apply,smul_eq_mul]
 have orig:H.g y u v=H.g y v u:=by
   obtain ⟨A,fr⟩:=H.lorentz y
   rw [fr u v,fr v u];simp only [mul_comm]
 rw [orig,mul_comm (H.g y (H.T y) u) (H.g y (H.T y) v)]

private theorem tod6_actual_three_uniform_columns_evaluate_the_same_base_gram_square
 (B:ChartBilinear)(K:Ix3→E)(b:Tangent):
 B (∑i:Ix3,b i • K i) (∑i:Ix3,b i • K i)=spinPhysicalQuadratic (actualNativeFiniteFaceGram B K) b:=by
 unfold spinPhysicalQuadratic
 simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
 conv_lhs => rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _
 change b j*(b i*B (K i) (K j))=B (K i) (K j)*b i*b j
 ring

/-- A physical observer on one of the old comparison spheres is described
by its actual base-unit square and its three original tangent columns.
These force it (up to its time hand) to be exactly the observer read by
the regular graph at the same spacetime event. No agreement of observers,
tilts, orientations, stationary lapse values, or an extra frame is input. -/
theorem c30rTod6_every_actual_base_unit_observer_normal_to_the_true_three_tangent_columns_of_a_positive_finite_filling_is_its_same_coordinate_observer_or_the_opposite
 (Q:ActualNormalizedErnstPotentials H)(X:E→M)(μ ν s:ℝ)(w:V→ℝ)(x:V)(dx:DifferentiableAt ℝ w x):
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let j:=actualGraphTiltedRepackImmersion w
 let z:=j x
 let y:=X (F z)
 let J:E→L[ℝ]TVec y:=(mfderiv NativeSpaceTimeModel STModel X (F z)).comp F
 let G:=c30rTod6FinitePhysicalRegularSharpFamily Q X μ ν s
 let P:=actualGraphVerticalPhysicalSlope w
 let o:=c30rTod6RimObserverWrittenByItsTrueFiniteGraph Q X μ ν s z P
 0<c30rGlobalL Q s y→(G z).transpose=G z→IsUnit (G z).det→
 (∃A:E≃L[ℝ]E,∀u v,chartB G z u v=graphMinkowskiPair (A u) (A v))→
 0<stationaryGraphPressure G P z→
 ∀m:TVec y,c30rGlobalBaseTensor Q s y m m= -1→
  (∀i:Ix3,c30rGlobalBaseTensor Q s y m (J (fderiv ℝ j x (endUnitAxis i)))=0)→
  (⟨s,y,m⟩:C30RTod6OnePhysicalRimObservation M)=o ∨
  (⟨s,y,m⟩:C30RTod6OnePhysicalRimObservation M)=c30rTod6FlipTheSameRimObserver o:=by
 intro F j z y J G P o lp sy nd geom press m mu mo
 let N:=stationaryGraphNormalCoord G P z
 let h:=c30rGlobalBaseTensor Q s y
 let sharp:=c30rGlobalSharpTensor Q s y
 let D:=fderiv ℝ j x
 let col:=fun i:Ix3=>J (D (endUnitAxis i))
 let n:TVec y:=(c30rGlobalL Q s y)^(-(1/3):ℝ) • J N
 obtain ⟨su,_,so⟩:=c30rTod5_the_exact_written_normal_of_every_actual_positive_graph_pressure_is_unit_future_and_orthogonal_to_the_same_graph G w x dx sy nd press
 have pull(u v:E):chartB G z u v=sharp (J u) (J v):=
   c30rTod6_the_true_regular_frame_reads_both_slots_of_the_physical_field_in_the_same_original_material_event (c30rGlobalSharpTensor Q s) X μ ν z u v
 have realunit:sharp (J N) (J N)= -1:=(pull N N).symm.trans su
 obtain ⟨nu,no,_,_⟩:=c30rTod6_at_a_true_material_event_the_actual_base_unit_normal_is_the_conformally_rescaled_sharp_normal_and_reads_the_same_physical_lapse Q s y (J N) lp realunit
 have north(i:Ix3):h n (col i)=0:=no (col i) ((pull N (D (endUnitAxis i))).symm.trans (so _))
 obtain ⟨A,frame⟩:=geom
 have pos(b:Tangent)(bn:b≠0):0<spinPhysicalQuadratic (actualNativeFiniteFaceGram h col) b:=by
   let v:V:=WithLp.toLp 2 b
   have vn:v≠0:=by intro eq;apply bn;funext i;exact congrArg (fun u:V=>u i) eq
   have dl:D v=actualAxisRepack.symm (fderiv ℝ w x v,v):=actualGraph_same_tilted_repack_immersion_true_differential w x v dx
   have dn:D v≠0:=by
     intro eq
     have r:actualAxisRepack.symm (fderiv ℝ w x v,v)=actualAxisRepack.symm (0,0):=by rw [←dl,eq];exact actualAxisRepack.symm.map_zero.symm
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
   have gram:h (∑i:Ix3,b i • col i) (∑i:Ix3,b i • col i)=spinPhysicalQuadratic (actualNativeFiniteFaceGram h col) b:=
       tod6_actual_three_uniform_columns_evaluate_the_same_base_gram_square h col b
   exact base.trans_eq (by simpa only [sum] using gram)
 have eq:=tod6_two_actual_normals_to_one_spacelike_three_plane_have_no_other_physical_choice h col n m
   (tod6_the_base_metric_at_the_actual_exterior_has_the_original_symmetric_hand Q s y n m) pos north nu mo mu
 rcases eq with eq|eq
 · left;rw [eq];rfl
 · right;rw [eq];rfl
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_every_actual_base_unit_observer_normal_to_the_true_three_tangent_columns_of_a_positive_finite_filling_is_its_same_coordinate_observer_or_the_opposite
