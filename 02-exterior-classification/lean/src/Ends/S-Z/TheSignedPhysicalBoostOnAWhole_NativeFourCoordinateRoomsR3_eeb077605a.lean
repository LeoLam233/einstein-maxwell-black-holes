import C30RSeatEndsTheSameBalancedSignedReturnGermMakesTheOriginalMetricAndFaradayExactlyWeightedAtEveryPointInItsOwnTwoNormalAndGenuineAngularTangentSlots
import C30RSeatEndsThePhysicalWriterOfThePositiveQuadrantOfEveryOriginalRegisteredGaussianArmHasASmoothFourDimensionalInverseInItsOwnFermiRoomWithoutAdjoiningAMissingVertexR3
import TOD2_CORNER_GNC_ACTUAL_FOUR_BOOST_TRUE_LINEAR_R2
import TOD4_GRAPH_FACE_ACTUAL_BOOST_TAYLOR_PARITY_R4
import integration_tod3.RestActualNativeSpacetimeTensorPull
open Set Filter Function Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput WedgeEdge Tod3.RestHarmonic Tod4
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => ℝ×ℝ
local notation "E" => SpaceTimeModel
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]

/-- Re-express the two signed physical legs and that same original angular
chart in the native four real coordinates. Smoothness is asserted of the
two *physical* pulled back fields throughout an open set, and the equality
of their stationary jets holds at every angular axis in that set. -/
theorem the_signed_stationary_physical_return_keeps_the_original_metric_and_faraday_smooth_and_exactly_boost_weighted_in_each_unchanged_native_angular_room
 (H:ClassificationInput (M:=M) (S:=S))(Y:(Ω)×C→M)(i:C)(T a:ℝ):
 let I:=𝓘(ℝ,ℝ×ℝ);let L:=I.prod I
 let c:=chartAt (ℝ×ℝ) i;let p:=nativeArmNormalCoord i ((0:ℝ×ℝ),i)
 let χ:=fun x:E=>((x 0,x 1),c.symm (x 2,x 3))
 let j:=Y∘χ;let P:=gncActualFourQuadrantBoostCL a
 let g:=restMassActualNativeSpacetimeTensorPull j H.g;let F:=restMassActualNativeSpacetimeTensorPull j H.F
 (∀ᶠ z in 𝓝 ((0:ℝ×ℝ),i),ContMDiffAt L STModel ∞ Y z)→
 (∀ᶠ z in 𝓝 ((0:ℝ×ℝ),i),H.flow.eval T (Y z)=Y ((a*z.1.1,a⁻¹*z.1.2),z.2))→
 ∃O:Opens E,p∈O ∧
 (∀x∈O,ContMDiffAt STModel STModel ∞ j x) ∧
 (∀b k,ContDiffOn ℝ ∞ (fun z=>g z b k) O ∧ ContDiffOn ℝ ∞ (fun z=>F z b k) O) ∧
 (∀x∈O,∀b k:Ix4,g x b k=actualFaceBoostScalar a b*actualFaceBoostScalar a k*g (P x) b k ∧
                       F x b k=actualFaceBoostScalar a b*actualFaceBoostScalar a k*F (P x) b k) ∧
 (∀x∈O,H.flow.eval T (j x)=j (P x)):=by
 intro I L c p χ j P g F sm eq
 have vals:=nativeArmNormalCoord_values i ((0:ℝ×ℝ),i)
 have h0:p 0=0:=vals.1;have h1:p 1=0:=vals.2.1
 have ha:(p 2,p 3)=c i:=vals.2.2
 have fix:P p=p:=(gnc_actual_four_quadrant_boost_is_same_linear_map _ _).trans (gnc_actual_four_quadrant_boost_fixes_whole_label_axis _ _ h0 h1)
 have here:χ p=((0:ℝ×ℝ),i):=by
   change ((p 0,p 1),c.symm (p 2,p 3))=_;rw [h0,h1,ha,c.left_inv (mem_chart_source _ i)];rfl
 let N:E→L[ℝ]Ω:=(axisRead 0).prod (axisRead 1)
 let A:E→L[ℝ]Ω:=(axisRead 2).prod (axisRead 3)
 have atA:A p∈c.target:=by change (p 2,p 3)∈c.target;rw [ha];exact c.map_source (mem_chart_source _ i)
 have b(x:E)(u:A x∈c.target):ContMDiffAt STModel L ∞ χ x:=by
   have B:ContMDiffAt I I ∞ c.symm (A x):=(contMDiffOn_chart_symm (I:=I) (x:=i)).contMDiffAt (c.open_target.mem_nhds u)
   have dA:ContMDiffAt STModel I ∞ (A:E→Ω) x:=contMDiffAt_iff_contDiffAt.mpr A.contDiff.contDiffAt
   have dN:ContMDiffAt STModel I ∞ (N:E→Ω) x:=contMDiffAt_iff_contDiffAt.mpr N.contDiff.contDiffAt
   exact dN.prodMk (B.comp x dA)
 have χt:Tendsto χ (𝓝 p) (𝓝 ((0:ℝ×ℝ),i)):=by simpa only [←here] using (b p atA).continuousAt.tendsto
 have args(x:E):χ (P x)=((a*(χ x).1.1,a⁻¹*(χ x).1.2),(χ x).2):=by
   obtain ⟨u,v,w,z⟩:=gnc_actual_four_quadrant_boost_reads_all_coordinates a x
   change (((P x) 0,(P x) 1),c.symm ((P x) 2,(P x) 3))=_
   rw [show P x=gncActualFourQuadrantBoost a x from gnc_actual_four_quadrant_boost_is_same_linear_map _ _]
   change (gncActualFourQuadrantBoost a x) 0=a*x 0 at u
   change (gncActualFourQuadrantBoost a x) 1=x 1/a at v
   change (gncActualFourQuadrantBoost a x) 2=x 2 at w
   change (gncActualFourQuadrantBoost a x) 3=x 3 at z
   rw [u,v,w,z,div_eq_mul_inv,mul_comm (x 1)]
 have mov:∀ᶠ x:E in 𝓝 p,H.flow.eval T (j x)=j (P x):=by
   filter_upwards [χt.eventually eq] with x hx
   change H.flow.eval T (Y (χ x))=Y (χ (P x));rw [args];exact hx
 have good:∀ᶠ x:E in 𝓝 p,ContMDiffAt STModel STModel ∞ j x:=by
   filter_upwards [χt.eventually sm,A.continuous.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds atA)] with x hx ax
   exact hx.comp x (b x ax)
 have pp:Tendsto P (𝓝 p) (𝓝 p):=by simpa only [fix] using (P.continuous.continuousAt (x:=p)).tendsto
 have cols(k:Ix4):P (eAxis k)=actualFaceBoostScalar a k • eAxis k:=by
   have e:=gnc_actual_four_quadrant_boost_true_derivative_normal_eigenvalues a p
   rw [(gnc_actual_four_quadrant_boost_has_true_fderiv a p).fderiv] at e
   fin_cases k
   · simpa [P,actualFaceBoostScalar,actualFaceBoostExponent] using e.1
   · simpa [P,actualFaceBoostScalar,actualFaceBoostExponent] using e.2.1
   · simpa [P,actualFaceBoostScalar,actualFaceBoostExponent] using e.2.2.1
   · simpa [P,actualFaceBoostScalar,actualFaceBoostExponent] using e.2.2.2
 have paid:∀ᶠ x:E in 𝓝 p,∀b k:Ix4,g x b k=actualFaceBoostScalar a b*actualFaceBoostScalar a k*g (P x) b k ∧
                                 F x b k=actualFaceBoostScalar a b*actualFaceBoostScalar a k*F (P x) b k:=by
   filter_upwards [good,pp.eventually good,eventually_eventually_nhds.mpr mov] with x gx px tx
   let Φ:=H.flow.eval T
   let V:=mfderiv STModel STModel j x;let W:=mfderiv STModel STModel j (P x)
   have eqv:(Φ∘j)=ᶠ[𝓝 x](j∘P):=tx
   have ch:=eqv.mfderiv_eq (I:=STModel) (I':=STModel)
   rw [mfderiv_comp x ((H.metric_stationary T).1.contMDiffAt.mdifferentiableAt (by simp)) (gx.mdifferentiableAt (by simp)),
       mfderiv_comp x (px.mdifferentiableAt (by simp)) (mdifferentiableAt_iff_differentiableAt.mpr P.differentiableAt),mfderiv_eq_fderiv,P.fderiv] at ch
   have col(k:Ix4):(H.framePush T (j x)) (V (eAxis k))=W (P (eAxis k)):=
     congrArg (fun D:E→L[ℝ]E=>D (eAxis k)) ch
   have point:Φ (j x)=j (P x):=eqv.self_of_nhds
   intro b k
   have plain(B:MetricField M)(inv:∀u v,B (j x) u v=B (Φ (j x)) (H.framePush T (j x) u) (H.framePush T (j x) v)):
      restMassActualNativeSpacetimeTensorPull j B x b k=actualFaceBoostScalar a b*actualFaceBoostScalar a k*restMassActualNativeSpacetimeTensorPull j B (P x) b k:=by
     change B (j x) (V (eAxis b)) (V (eAxis k))=actualFaceBoostScalar a b*actualFaceBoostScalar a k*B (j (P x)) (W (eAxis b)) (W (eAxis k))
     rw [inv,point,col,col,cols,cols,map_smul,map_smul]
     simp only [map_smul,smul_apply,smul_eq_mul];ring
   exact ⟨plain H.g ((H.metric_stationary T).2 _),plain H.F ((H.field_stationary T).2 _)⟩
 obtain ⟨O,inside,oo,po⟩:=_root_.mem_nhds_iff.mp (show ∀ᶠ x:E in 𝓝 p,ContMDiffAt STModel STModel ∞ j x ∧ (∀b k:Ix4,g x b k=actualFaceBoostScalar a b*actualFaceBoostScalar a k*g (P x) b k ∧ F x b k=actualFaceBoostScalar a b*actualFaceBoostScalar a k*F (P x) b k) ∧ H.flow.eval T (j x)=j (P x) from good.and (paid.and mov))
 have js:ContMDiffOn STModel STModel ∞ j O:=fun x hx=>(inside hx).1.contMDiffWithinAt
 exact ⟨⟨O,oo⟩,po,fun _ hx=>(inside hx).1,fun b k=>⟨rest_mass_actual_native_spacetime_tensor_smooth_of_actual_tensor j H.g H.g_smooth O oo js b k,
   rest_mass_actual_native_spacetime_tensor_smooth_of_actual_tensor j H.F H.F_smooth O oo js b k⟩,fun _ hx=>(inside hx).2.1,fun _ hx=>(inside hx).2.2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_signed_stationary_physical_return_keeps_the_original_metric_and_faraday_smooth_and_exactly_boost_weighted_in_each_unchanged_native_angular_room
