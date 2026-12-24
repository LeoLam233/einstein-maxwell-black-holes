import C30RSeatEndsTheOneActuallyCountedWhollyAttainedBoostHasJointPhysicalTimeAndItsOwnSharpFiniteAngleAtlasOnThatVerySameSignedTubeR2
import C30RSeatEndsTheIntrinsicFourColumnsOfAnyGenuineSignedDoubleExponentialProduceTwoRegularPhysicalFieldsAndTheirExactRindlerBlockInItsUnchangedOriginalAngularChartR2
import C30RSeatEndsTheTrueCompleteAngularBodyMakesOneFiniteRindlerCoverWithOneActualWidthAndUniformCurvatureAndSharpTwoFieldOrdersForAllOfItsPresentAndOmittedCorners
open Set Filter Function Topology MeasureTheory TopologicalSpace
open scoped Topology Manifold ContDiff Interval
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance
noncomputable section
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

local notation "E" => SpaceTimeModel
theorem a_true_positive_tube_over_the_whole_normalized_radius_range_contains_the_small_positive_square_of_the_very_same_physical_exponential
 {C:Type*}{M':Type*}(O:Set M')(Y:((ℝ×ℝ)×C)→M')(d:ℝ)(dp:0<d)
 (positive:∀r∈Ioo (0:ℝ) d,∀m:C,∀s:ℝ,Y ((r*Real.exp s,r*Real.exp (-s)),m)∈O):
 ∀p∈truePositiveNormalSquare d,∀m,Y (p,m)∈O:=by
 rintro ⟨A,B⟩ hp m
 obtain ⟨⟨ap,ad⟩,bp,bd⟩:=hp
 let r:=Real.sqrt (A*B)
 have rp:0<r:=Real.sqrt_pos.2 (mul_pos ap bp)
 have rd:r<d:=(Real.sqrt_lt' dp).2 (by rw [pow_two];exact mul_lt_mul'' ad bd ap.le bp.le)
 let u:=Real.log (A/r)
 have ea:Real.exp u=A/r:=Real.exp_log (div_pos ap rp)
 have ee:r*Real.exp u=A:=by rw [ea];field_simp
 have eb:r*Real.exp (-u)=B:=by
   rw [Real.exp_neg,ea,inv_div];have rr:r^2=A*B:=Real.sq_sqrt (mul_pos ap bp).le
   field_simp
   nlinarith only [rr]
 have yes:=positive r ⟨rp,rd⟩ m u
 rw [ee,eb] at yes
 exact yes

theorem the_wholly_attained_physical_end_of_the_given_counted_reader_has_its_true_two_field_finite_rindler_atlas_and_bounded_physical_mean_curvature_on_the_levels_of_its_balanced_time
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (x:SpaceModel)(xR:H.R<‖x‖)(c:edgeComponents R.sectionSet)
 (φ:↥c.val→H.originalPhysicalSeparatedDoubleSurface)(emb:IsOpenEmbedding φ)
 (kc:IsCompact (range φ))(kn:IsConnected (range φ))
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
 (D:PhysicalReferenceForOneOriginalMark R c)(reg:OriginalAttainedMarkedPhysicalCountingSource R c φ B D)
 (T:ℝ)(tp:0<T)(period:∀y,D.P.eval T y=y):
 let X:=H.originalPhysicalSeparatedDoubleSurface;let I:=𝓘(ℝ,ℝ×ℝ)
 let K:TopologicalSpace.Opens X:=⟨range φ,emb.isOpen_range⟩
 ∃ch:ChartedSpace (ℝ×ℝ) X,letI :ChartedSpace (ℝ×ℝ) X:=ch
 ∃(h:X→ℝ)(a:ℝ),let κ:=Real.log a/T;let g:=theGenuineMarkedMiddleGain B h
 let w:=fun m:X=>(∫s in (0:ℝ)..T,Real.log (g s m))/T
 let q:=fun m:↥K=>m.val.val.point
 let k:=fun m:↥K=>Real.exp (-w m.val) • (B m.val).gaugedOutgoing (h m.val)
 let n:=fun m:↥K=>Real.exp (w m.val) • (B m.val).gaugedIncoming (h m.val)
 let Y:=fun z:(ℝ×ℝ)×↥K=>H.actualExpBase (originalCornerNormalPhase q k n z.2 z.1.1 z.1.2)
 IsManifold I ∞ X ∧ ContMDiff I STModel ∞ (fun m:X=>m.val.point) ∧ ContMDiff (RModel.prod I) I ∞ (fun z:ℝ×X=>H.originalDoubleKillingLabel z.1 z.2) ∧ (∀m,0<h m) ∧ 1<a ∧ 0<κ ∧
 (∀m∈range φ,ContMDiffAt I RModel ∞ w m ∧ SameOriginalMaterialObserverLegReading H B h m) ∧
 (∀s y,g s (φ y)*Real.exp (w (φ (D.P.eval s y))-w (φ y))=Real.exp (κ*s)) ∧
 (∀m:↥K,
   (∀ᶠ z:(ℝ×ℝ)×↥K in 𝓝 (0,m),∃W:OpenPartialHomeomorph ((ℝ×ℝ)×↥K) M,
     z∈W.source ∧ Y=ᶠ[𝓝 z]W ∧ ContMDiffAt (I.prod I) STModel ∞ Y z ∧ ContMDiffAt STModel (I.prod I) ∞ W.symm (Y z)) ∧
   (∀ᶠ z:(ℝ×ℝ)×↥K in 𝓝 (0,m), (∃v,H.Flight 1 (originalCornerNormalPhase q k n z.2 z.1.1 z.1.2) v) ∧
     H.flow.eval T (Y z)=Y ((a*z.1.1,a⁻¹*z.1.2),z.2)) ∧
   Y (0,m)=q m ∧
   (∀u v:ℝ×ℝ,(show SpaceTimeModel from mfderiv (I.prod I) STModel Y (0,m) (u,v))=
      u.1 • k m+u.2 • n m+(show SpaceTimeModel from mfderiv I STModel q m v)) ∧
   H.g (q m) (k m) (k m)=0 ∧ H.g (q m) (n m) (n m)=0 ∧ H.g (q m) (k m) (n m)=1/2 ∧
   FutureCausal H.g H.timeDirection (q m) (k m) ∧ FutureCausal H.g H.timeDirection (q m) (-(n m)) ∧
   ∀v:ℝ×ℝ,let u:SpaceTimeModel:=mfderiv I STModel q m v
     H.g (q m) (k m) u=0 ∧ H.g (q m) (n m) u=0 ∧ (v≠0→0<H.g (q m) u u)) ∧
 (∃δ>0,∀r∈Ioo 0 δ,∀m:↥K,∀b:ℝ,Y ((r*Real.exp b,r*Real.exp (-b)),m)∈H.outside) ∧
 (∀s:ℝ,∀y:↥c.val,∀A B':ℝ,let m:↥K:=⟨φ y,mem_range_self y⟩
   let p:↥K:=⟨φ (D.P.eval s y),mem_range_self _⟩
   Y ((A,B'),m)∈H.outside→H.flow.eval s (Y ((A,B'),m))=Y ((Real.exp (κ*s)*A,Real.exp (-(κ*s))*B'),p)) ∧ sameOriginalFiniteSharpAtlas H Y κ ∧ OriginalFiniteTrueAllTimeRindlerAtlas H Y κ :=by
 classical
 obtain ⟨ch,h,a,man,qs,ps,hp,ag,kp,smooth,bal,full,tube,move,sharp⟩:=
   the_actual_counted_wholly_attained_end_uses_one_jointly_smooth_original_angular_time_in_the_very_same_signed_room_and_all_order_two_field_estimates R x xR c φ emb kc kn B D reg T tp period
 let X:=H.originalPhysicalSeparatedDoubleSurface
 letI:ChartedSpace (ℝ×ℝ) X:=ch
 let I:=𝓘(ℝ,ℝ×ℝ)
 letI:IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ X:=man
 let K:Opens X:=⟨range φ,emb.isOpen_range⟩
 letI:CompactSpace (↥K):=isCompact_iff_compactSpace.mp kc
 let κ:=Real.log a/T
 let gain:=theGenuineMarkedMiddleGain B h
 let w:=fun m:X=>(∫s in (0:ℝ)..T,Real.log (gain s m))/T
 let q:=fun m:↥K=>m.val.val.point
 let k:=fun m:↥K=>Real.exp (-w m.val) • (B m.val).gaugedOutgoing (h m.val)
 let n:=fun m:↥K=>Real.exp (w m.val) • (B m.val).gaugedIncoming (h m.val)
 let Y:=fun z:(ℝ×ℝ)×↥K=>H.actualExpBase (originalCornerNormalPhase q k n z.2 z.1.1 z.1.2)
 refine ⟨ch,h,a,man,qs,ps,hp,ag,kp,smooth,bal,full,tube,move,sharp,?_⟩
 change OriginalFiniteTrueAllTimeRindlerAtlas H Y κ
 obtain ⟨d,dp,sat⟩:=tube
 have inside:=a_true_positive_tube_over_the_whole_normalized_radius_range_contains_the_small_positive_square_of_the_very_same_physical_exponential H.outside Y d dp sat
 have ap:0<a:=zero_lt_one.trans ag
 have law:Real.exp (κ*T)=a:=by dsimp only [κ];rw [div_mul_cancel₀ _ tp.ne',Real.exp_log ap]
 have ret(p:ℝ×ℝ)(hp:p∈truePositiveNormalSquare d)(_ht:(a*p.1,p.2/a)∈truePositiveNormalSquare d)(y:↥K):
    H.flow.eval T (Y (p,y))=Y ((a*p.1,p.2/a),y):=by
   obtain ⟨z,hz⟩:=y.property
   have yy:(⟨φ z,mem_range_self z⟩:↥K)=y:=Subtype.ext hz
   have hm:=move T z p.1 p.2
   rw [period] at hm
   change Y (p,⟨φ z,mem_range_self z⟩)∈H.outside→H.flow.eval T (Y (p,⟨φ z,mem_range_self z⟩))=Y ((Real.exp (κ*T)*p.1,Real.exp (-(κ*T))*p.2),⟨φ z,mem_range_self z⟩) at hm
   have scale:a⁻¹*p.2=p.2/a:=by rw [div_eq_mul_inv,mul_comm]
   rw [yy,Real.exp_neg,law,scale] at hm
   exact hm (inside p hp y)
 apply one_original_compact_angle_with_these_actual_material_room_writers_has_a_finite_unified_width_both_fields_at_all_orders_and_uniform_all_time_mean_curvatures
 intro y
 obtain ⟨room,_,zero,jet,kk,nn,kn,_,_,ort⟩:=full y
 let A:=mfderiv I STModel q y
 have origin:Y (0,y)=q y:=zero
 have gkk:H.g (Y (0,y)) (k y) (k y)=0:=origin.symm ▸ kk
 have gnn:H.g (Y (0,y)) (n y) (n y)=0:=origin.symm ▸ nn
 have gkn:H.g (Y (0,y)) (k y) (n y)=1/2:=origin.symm ▸ kn
 have gorth(v:ℝ×ℝ):H.g (Y (0,y)) (A v) (k y)=0 ∧ H.g (Y (0,y)) (A v) (n y)=0:=by
   rw [origin,H.norm_original_g_is_symmetric_at_physical_tangents (q y) (A v) (k y),H.norm_original_g_is_symmetric_at_physical_tangents (q y) (A v) (n y)]
   exact ⟨(ort v).1,(ort v).2.1⟩
 obtain ⟨O,op,regY,sm,neg,block,screen,tim⟩:=
   a_genuine_smooth_signed_physical_material_normal_room_reads_the_same_actual_two_fields_with_an_exact_half_null_pair_and_positive_screen_in_its_own_written_angle H Y y room (k y) (n y) A jet gkk gnn gkn gorth
 let θ:=chartAt (ℝ×ℝ) y
 let p:=nativeArmOriginalCenter y
 let χ:=fun z:E=>((z 0,z 1),θ.symm (z 2,z 3))
 let Z:=Y∘χ
 let g:Cov2:=restMassActualNativeSpacetimeTensorPull Z H.g
 let f:Cov2:=restMassActualNativeSpacetimeTensorPull Z H.F
 have p0:p 0=0:=by simp [p,nativeArmOriginalCenter,eAxis]
 have p1:p 1=0:=by simp [p,nativeArmOriginalCenter,eAxis]
 let V:Opens E:=⟨(O:Set E)∩{z:E|z 0<d ∧ z 1<d},O.isOpen.inter ((isOpen_lt (axisRead 0).continuous continuous_const).inter (isOpen_lt (axisRead 1).continuous continuous_const))⟩
 have vp:p∈V:=⟨op,p0.symm ▸ dp,p1.symm ▸ dp⟩
 have incl:(V:Set E)⊆O:=inter_subset_left
 refine ⟨θ,mem_chart_source _ y,Z,?_⟩
 change OriginalCountedRindlerRoom H Y Z θ.symm κ p
 apply the_literal_one_sided_event_reading_and_true_return_of_the_original_counted_chart_give_its_two_field_rindler_model_and_all_time_level_curvatures H Y Z θ.symm T a κ d ag dp p p0 p1 ret (Eventually.of_forall (fun _ _ _=>rfl)) V vp g f
 · exact fun j l=>⟨((sm j l).1).mono incl,((sm j l).2).mono incl⟩
 · exact fun z hz=>neg z hz.1
 · intro z hz az bz;exact ⟨regY z hz.1,inside _ ⟨⟨az,hz.2.1⟩,bz,hz.2.2⟩ _,rfl,rfl⟩
 · exact block
 · exact screen
 · exact tim
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_wholly_attained_physical_end_of_the_given_counted_reader_has_its_true_two_field_finite_rindler_atlas_and_bounded_physical_mean_curvature_on_the_levels_of_its_balanced_time
