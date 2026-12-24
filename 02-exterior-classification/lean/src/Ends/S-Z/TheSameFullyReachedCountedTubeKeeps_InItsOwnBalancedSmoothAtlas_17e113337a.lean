import C30RSeatEndsTheSameFullyAttainedMaterialEndWithItsTruePositiveReturnHasAnActuallyInvertibleSmoothSpacetimeTubeInTheBalancedPhysicalDoubleNormalFrameCarryingItsOwnMeasuredAngularMetricR2
import C30RSeatEndsTheGenuineBoostBalancedNormalLegsHaveTheirExactOriginalNullTimeSignsAndAreOrthogonalToEveryAngularTangentOfTheSurfaceActuallyFixedByTheirPositiveReturnR3
import C30RSeatEndsTheTwoGenuineNormalColumnsOfTheOnePhysicalDoubleExponentialAndTheTrueAngularDerivativeAreItsEntireIntrinsicFirstJetAtEachAngularOriginR2
import C30RSeatEndsTheAngularSurfaceOfTheSameActualWholeOpenMaterialOriginBodyRetainsTheStrictPositiveOriginalMetricOnEveryTangentInItsRestrictedAtlasR2
import TOD6_OTHER_END_ACTUAL_C30R_ANY_REAL_STATIONARY_TIME_BETWEEN_TWO_MOVING_ACTUAL_CORNER_LABELS_TRANSPORTS_THEIR_ENTIRE_TRUE_NORMAL_EXPONENTIAL_WEDGES_AND_PAYS_THE_RECIPROCAL_BOOST_IN_INDEPENDENT_RECEIVING_FRAMES
open Set Filter Function Topology MeasureTheory
open scoped Topology Manifold ContDiff Interval
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- A true period on this same counted material component determines a signed
physical room, not only a topological quadrant. Its true two null and angular
legs give the nondegenerate metric at the axis. The actual original isometry
acts on both signs wherever these short geodesic flights are admitted. -/
theorem the_actual_balanced_fully_attained_tube_keeps_its_original_smooth_joint_angular_time_and_point_map_together_with_the_four_normal_and_screen_legs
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
   (∀ᶠ z:(ℝ×ℝ)×↥K in 𝓝 (0,m),∃E:OpenPartialHomeomorph ((ℝ×ℝ)×↥K) M,
     z∈E.source ∧ Y=ᶠ[𝓝 z]E ∧ ContMDiffAt (I.prod I) STModel ∞ Y z ∧ ContMDiffAt STModel (I.prod I) ∞ E.symm (Y z)) ∧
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
 ∀s:ℝ,∀y:↥c.val,∀A B':ℝ,let m:↥K:=⟨φ y,mem_range_self y⟩
   let p:↥K:=⟨φ (D.P.eval s y),mem_range_self _⟩
   Y ((A,B'),m)∈H.outside→H.flow.eval s (Y ((A,B'),m))=Y ((Real.exp (κ*s)*A,Real.exp (-(κ*s))*B'),p):=by
 classical
 intro X I K
 obtain ⟨ch,h,a,man,hp,gt,kp,sw,⟨qs,ps,legs⟩,tube,⟨positive,signed⟩,rate,move⟩:=
  the_positive_return_of_this_counted_wholly_attained_end_produces_a_bismooth_signed_spacetime_tube_for_its_very_same_normalized_full_time_physical_writer_and_positive_angular_metric R x xR c φ emb kc kn B D reg T tp period
 letI :ChartedSpace (ℝ×ℝ) X:=ch
 letI :IsManifold I ∞ X:=man
 let κ:=Real.log a/T
 let g:=theGenuineMarkedMiddleGain B h
 let w:=fun m:X=>(∫s in (0:ℝ)..T,Real.log (g s m))/T
 let q:=fun m:↥K=>m.val.val.point
 let k:=fun m:↥K=>Real.exp (-w m.val) • (B m.val).gaugedOutgoing (h m.val)
 let n:=fun m:↥K=>Real.exp (w m.val) • (B m.val).gaugedIncoming (h m.val)
 let Y:=fun z:(ℝ×ℝ)×↥K=>H.actualExpBase (originalCornerNormalPhase q k n z.2 z.1.1 z.1.2)
 let Yold:=fun z:(ℝ×ℝ)×↥K=>H.actualExpBase (originalCornerNormalPhase (fun m:X=>m.val.point)
    (fun m=>(B m).gaugedOutgoing (h m)) (fun m=>(B m).gaugedIncoming (h m)) z.2.val
    (z.1.1*Real.exp (-w z.2.val)) (z.1.2*Real.exp (w z.2.val)))
 have key:Y=Yold:=by
   funext z;unfold Y Yold originalCornerNormalPhase k n q
   rw [smul_smul,smul_smul]
 have full(m:↥K):∀ᶠ z:(ℝ×ℝ)×↥K in 𝓝 (0,m),∃E:OpenPartialHomeomorph ((ℝ×ℝ)×↥K) M,
     z∈E.source ∧ Y=ᶠ[𝓝 z]E ∧ ContMDiffAt (I.prod I) STModel ∞ Y z ∧ ContMDiffAt STModel (I.prod I) ∞ E.symm (Y z):=by
   rw [key];exact signed m
 have upos:=the_positive_original_screen_metric_of_a_physical_point_map_stays_positive_on_all_nonzero_angular_vectors_of_each_unchanged_open_material_body H (fun m:X=>m.val.point) K qs (fun m _=>positive m)
 have qsm:ContMDiff I STModel ∞ q:=qs.comp (contMDiff_subtype_val (U:=K))
 obtain ⟨eqv,a',_,reads⟩:=a_positive_angular_return_of_the_same_wholly_attained_counted_end_has_one_mark_and_gauge_independent_strictly_expanding_normal_multiplier R x xR c φ emb.isOpen_range kn B D reg T tp period
 have fix(y:↥c.val):H.originalDoubleKillingLabel T (φ y)=φ y:=(eqv T y).symm.trans (congrArg φ (period y))
 have fixK(m:↥K):H.originalDoubleKillingLabel T m.val=m.val:=by obtain ⟨y,hy⟩:=m.prop;rw [←hy];exact fix y
 have atK(m:↥K):H.flow.eval T (q m)=q m:=congrArg (fun u:X=>u.val.point) (fixK m)
 have price(y:↥c.val):g T (φ y)=a:=by
   have v:=rate T y
   rw [period,sub_self,Real.exp_zero,mul_one,div_mul_cancel₀ _ tp.ne',Real.exp_log (zero_lt_one.trans gt)] at v
   exact v
 obtain ⟨y₀⟩:Nonempty ↥c.val:=by obtain ⟨z,⟨y,eq⟩⟩:=kn.nonempty;exact ⟨y⟩
 have aa:a'=a:=by
   have e:2*H.g (φ y₀).val.point (H.framePush T (φ y₀).val.point ((B (φ y₀)).gaugedOutgoing (h (φ y₀)))) ((B (φ y₀)).gaugedIncoming (h (φ y₀)))=a':=(reads y₀ (h _) (hp _)).2.2
   have val:g T (φ y₀)=a':=by
     unfold g theGenuineMarkedMiddleGain;rw [fix];exact e
   exact val.symm.trans (price y₀)
 have eig(m:↥K):H.framePush T (q m) (k m)=a • k m ∧ H.framePush T (q m) (n m)=a⁻¹ • n m:=by
   obtain ⟨m,hm⟩:=m
   obtain ⟨y,rfl⟩:=hm
   have r:=reads y (h (φ y)) (hp _)
   rw [aa] at r
   unfold k n
   rw [map_smul,map_smul,r.1,r.2.1]
   constructor <;> simp only [smul_smul] <;> rw [mul_comm]
 refine ⟨ch,h,a,man,qs,ps,hp,gt,kp,fun m hm=>⟨sw m hm,(legs m hm).1⟩,rate,?_,?_,?_⟩
 · intro m
   have base:ContinuousAt (Subtype.val:↥K→X) m:=continuous_subtype_val.continuousAt
   have ca:ContinuousAt (fun y:↥K=>chartForward (q m) (q y) (k y)) m:=by
     have h':=(legs m.val m.property).2.2.1.continuousAt.comp (f:=Subtype.val) base
     convert h' using 1
     funext v;exact map_smul _ _ _
   have cb:ContinuousAt (fun y:↥K=>chartForward (q m) (q y) (n y)) m:=by
     have h':=(legs m.val m.property).2.2.2.continuousAt.comp (f:=Subtype.val) base
     convert h' using 1
     funext v;exact map_smul _ _ _
   obtain ⟨O,oo,cent,pay⟩:=H.any_true_stationary_translation_of_an_actual_separated_corner_carries_the_whole_original_two_normal_exponential_patch_to_the_independently_chosen_receiving_corner_even_when_the_label_and_scale_change (Subtype.val:↥K→X) k n m base (Subtype.val:↥K→X) k n ca cb
   have closedReturn:∀ᶠ z:(ℝ×ℝ)×↥K in 𝓝 (0,m),(∃v,H.Flight 1 (originalCornerNormalPhase q k n z.2 z.1.1 z.1.2) v) ∧ H.flow.eval T (Y z)=Y ((a*z.1.1,a⁻¹*z.1.2),z.2):=by
     filter_upwards [oo.mem_nhds cent] with z hz
     exact ⟨(pay z hz).1,H.actual_stationary_acts_on_same_corner_normal_exp T q k n z.2 z.2 z.1.1 z.1.2 a (atK _) (eig _).1 (eig _).2 (pay z hz).1⟩
   obtain ⟨_,_,_,js,_⟩:=(full m).self_of_nhds
   obtain ⟨zero,jet⟩:=the_one_intrinsic_first_jet_of_the_true_signed_physical_exponential_at_zero_is_its_two_unchanged_native_normal_legs_and_its_original_angular_tangent H q k n m js
   obtain ⟨kk,nn,kn',fu,pa⟩:=both_reciprocally_balanced_original_normal_legs_at_the_same_genuine_double_mark_have_their_true_null_squares_physical_future_and_past_signs_and_exact_half_pairing (B m.val) (h m.val) (w m.val) (hp _)
   refine ⟨full m,closedReturn,zero,jet,kk,nn,kn',fu,pa,?_⟩
   intro v
   have orth:=on_the_real_angular_surface_fixed_by_this_stationary_time_the_two_nonunit_normal_eigenlegs_are_orthogonal_to_the_actual_derivative_of_its_same_physical_point_map H q m T a (k m) (n m) ((qsm m).mdifferentiableAt (by simp)) atK gt (eig m).1 (eig m).2 v
   exact ⟨orth.2.1,orth.2.2,upos m v⟩
 · obtain ⟨δ,dp,tube⟩:=tube
   refine ⟨δ,dp,?_⟩
   intro r hr m b
   change Y ((r*Real.exp b,r*Real.exp (-b)),m)∈H.outside
   rw [key]
   obtain ⟨m,hm⟩:=m
   obtain ⟨y,rfl⟩:=hm
   exact ((tube r hr y).1 b).2
 · intro s y A B' m p outside
   change Y ((A,B'),m)∈H.outside at outside
   change H.flow.eval s (Y ((A,B'),m))=Y ((Real.exp (κ*s)*A,Real.exp (-(κ*s))*B'),p)
   rw [key] at outside ⊢
   exact move s y A B' outside
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_balanced_fully_attained_tube_keeps_its_original_smooth_joint_angular_time_and_point_map_together_with_the_four_normal_and_screen_legs
