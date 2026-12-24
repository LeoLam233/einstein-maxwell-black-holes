import C30RSeatEndsTheSameWhollyAttainedCountedBoostHasItsActualSignedSpacetimeReturnGermAndAllFourTrueMetricColumnsAtTheOriginOfItsOwnSmoothBalancedRoomR4
import C30RSeatEndsTheSameAuthenticEntirelyReachedMaterialBoostHasItsActualMetricAndFaradaySharpToAllOrdersOnOpenAngularRoomsOfItsOwnPhysicalZeroSheetR3
import C30RSeatEndsTheSameFullyAttainedMaterialEndWithItsTruePositiveReturnHasAnActuallyInvertibleSmoothSpacetimeTubeInTheBalancedPhysicalDoubleNormalFrameCarryingItsOwnMeasuredAngularMetricR2
import C30RSeatEndsTheGenuineBoostBalancedNormalLegsHaveTheirExactOriginalNullTimeSignsAndAreOrthogonalToEveryAngularTangentOfTheSurfaceActuallyFixedByTheirPositiveReturnR3
import C30RSeatEndsTheTwoGenuineNormalColumnsOfTheOnePhysicalDoubleExponentialAndTheTrueAngularDerivativeAreItsEntireIntrinsicFirstJetAtEachAngularOriginR2
import C30RSeatEndsTheAngularSurfaceOfTheSameActualWholeOpenMaterialOriginBodyRetainsTheStrictPositiveOriginalMetricOnEveryTangentInItsRestrictedAtlasR2
import TOD6_OTHER_END_ACTUAL_C30R_ANY_REAL_STATIONARY_TIME_BETWEEN_TWO_MOVING_ACTUAL_CORNER_LABELS_TRANSPORTS_THEIR_ENTIRE_TRUE_NORMAL_EXPONENTIAL_WEDGES_AND_PAYS_THE_RECIPROCAL_BOOST_IN_INDEPENDENT_RECEIVING_FRAMES
open Set Filter Function Topology MeasureTheory
open scoped Topology Manifold ContDiff Interval
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance
noncomputable section
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

local notation "E" => SpaceTimeModel
/-- The jet being priced is made from the actual original coefficient in
the unchanged chart centred at i. Angular points range over that chart's
own marked open patch. No common global coordinates are assumed. -/
def sameOriginalSharpDiagonalPrice {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C]
 (Y:((ℝ×ℝ)×C)→M)(B:MetricField M)(κ:ℝ)(word:List Ix4)(i:C)(b k:Ix4)(K:ℝ)
 (y:C)(r:ℝ):Prop:=
 let θ:=chartAt (ℝ×ℝ) i;let χ:=fun z:E=>((z 0,z 1),θ.symm (z 2,z 3))
 let f:=restMassActualNativeSpacetimeTensorPull (Y∘χ) B
 let m:ℝ:=((actualFaceBoostExponent b+actualFaceBoostExponent k:ℤ):ℝ)
 let u:=originalMixedPhysicalCoframeWord κ m word (fun z=>f z b k)
 let x:=nativeArmNormalCoord i ((0:ℝ×ℝ),y)
 let z:=x+r • (eAxis 0+eAxis 1)
 (actualGraphFaceMetricSign b*actualGraphFaceMetricSign k=1→|u z-u x|≤K*r^2) ∧
 (actualGraphFaceMetricSign b*actualGraphFaceMetricSign k≠1→|u z|≤K*r)

def sameOriginalFiniteSharpAtlas {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C]
 (H:ClassificationInput (M:=M) (S:=S))(Y:((ℝ×ℝ)×C)→M)(κ:ℝ):Prop:=
 ∃(N:Finset C)(V:C→Set C)(d:ℝ),0<d ∧ (∀i∈N,IsOpen (V i) ∧ V i⊆(chartAt (ℝ×ℝ) i).source) ∧
 (∀y:C,∃i∈N,y∈V i) ∧
 ∀B:MetricField M,B=H.g ∨ B=H.F→∀word:List Ix4,∀b k:Ix4,∃K≥0,∀i∈N,∀y∈V i,∀r∈Icc (0:ℝ) d,
     sameOriginalSharpDiagonalPrice Y B κ word i b k K y r

private theorem actualFiniteTube
 {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C][CompactSpace C]
 (H:ClassificationInput (M:=M) (S:=S))(Y:((ℝ×ℝ)×C)→M)(T a κ:ℝ)(ga:1<a)
 (sm:∀i:C,∀ᶠ z in 𝓝 ((0:ℝ×ℝ),i),ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,ℝ×ℝ)) STModel ∞ Y z)
 (ret:∀i:C,∀ᶠ z in 𝓝 ((0:ℝ×ℝ),i),H.flow.eval T (Y z)=Y ((a*z.1.1,a⁻¹*z.1.2),z.2)):
 sameOriginalFiniteSharpAtlas H Y κ:=by
 classical
 have localPrice(i:C):∃(V:Set C)(w:ℝ),IsOpen V ∧ i∈V ∧ V⊆(chartAt (ℝ×ℝ) i).source ∧ 0<w ∧
   ∀B:MetricField M,B=H.g ∨ B=H.F→∀word:List Ix4,∀b k:Ix4,∃K≥0,∀y∈V,∀r∈Icc (0:ℝ) w,
     sameOriginalSharpDiagonalPrice Y B κ word i b k K y r:=by
   obtain ⟨ε,ep,w,wp,localReads⟩:=the_same_true_stationary_material_return_on_a_signed_angular_room_gives_the_actual_metric_and_faraday_their_correct_diagonal_orders_for_every_fixed_scaled_physical_differential_word H Y i T a κ ga (sm i) (ret i)
   let θ:=chartAt (ℝ×ℝ) i
   let p:=fun y:C=>nativeArmNormalCoord i ((0:ℝ×ℝ),y)
   have pc:ContinuousAt p i:=(nativeArmNormalCoord_continuousAt i ((0:ℝ×ℝ),i) (mem_chart_source _ i)).comp (continuousAt_const.prodMk continuousAt_id)
   have nb:∀ᶠ y in 𝓝 i,y∈θ.source ∧ p y∈Metric.ball (p i) ε:=by
     filter_upwards [θ.open_source.mem_nhds (mem_chart_source _ i),pc.preimage_mem_nhds (Metric.ball_mem_nhds _ ep)] with u hu hv
     exact ⟨hu,hv⟩
   obtain ⟨V,sub,Vopen,vin⟩:=_root_.mem_nhds_iff.mp nb
   refine ⟨V,w,Vopen,vin,fun y hy=>(sub hy).1,wp,?_⟩
   intro B eq word b k
   let χ:=fun x:E=>((x 0,x 1),θ.symm (x 2,x 3))
   let f:=restMassActualNativeSpacetimeTensorPull (Y∘χ) B
   obtain ⟨K,kp,price⟩:=localReads f (by rcases eq with h|h;exact Or.inl (congrArg (fun b:MetricField M=>restMassActualNativeSpacetimeTensorPull (Y∘χ) b) h);exact Or.inr (congrArg (fun b:MetricField M=>restMassActualNativeSpacetimeTensorPull (Y∘χ) b) h)) word b k
   refine ⟨K,kp,?_⟩
   intro y hy r hr
   have vals:=nativeArmNormalCoord_values i ((0:ℝ×ℝ),y)
   exact price (p y) ⟨Metric.ball_subset_closedBall ((sub hy).2),vals.1,vals.2.1⟩ r hr
 choose V w vo vi vs wp bounds using localPrice
 obtain ⟨N,cover⟩:=isCompact_univ.elim_finite_subcover V vo (fun x _=>mem_iUnion.mpr ⟨x,vi x⟩)
 have lo(L:Finset C):∃d>0,∀i∈L,d≤w i:=by
   induction L using Finset.induction_on with
   | empty=>exact ⟨1,by norm_num,by simp⟩
   | @insert i L hi ih=>
     obtain ⟨d,dp,bd⟩:=ih
     refine ⟨min d (w i),lt_min dp (wp i),?_⟩
     intro j hj;rcases Finset.mem_insert.mp hj with rfl|hj
     · exact min_le_right _ _
     · exact (min_le_left _ _).trans (bd j hj)
 obtain ⟨δ,dp,wd⟩:=lo N
 refine ⟨N,V,δ,dp,fun i _=>⟨vo i,vs i⟩,fun y=>?_ ,?_⟩
 · obtain ⟨i,q⟩:=mem_iUnion.mp (cover (mem_univ y));obtain ⟨hi,hv⟩:=mem_iUnion.mp q;exact ⟨i,hi,hv⟩
 · intro B eq word b k
   choose K KP paid using fun i=>bounds i B eq word b k
   let total:=∑i∈N,K i
   have T0:0≤total:=Finset.sum_nonneg (fun i _=>KP i)
   refine ⟨total,T0,?_⟩
   intro i hi y hy r hr
   have inc:K i≤total:=Finset.single_le_sum (fun j _=>KP j) hi
   obtain ⟨even,odd⟩:=paid i y hy r ⟨hr.1,hr.2.trans (wd i hi)⟩
   exact ⟨fun p=>(even p).trans (mul_le_mul_of_nonneg_right inc (sq_nonneg r)),
          fun p=>(odd p).trans (mul_le_mul_of_nonneg_right inc hr.1)⟩

theorem the_wholly_attained_original_counted_material_end_has_its_actual_null_normal_model_and_its_real_periodic_physical_fields_on_one_finite_angular_atlas_with_correct_uniform_errors_at_every_fixed_order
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
 IsManifold I ∞ X ∧ (∀m,0<h m) ∧ 1<a ∧ 0<κ ∧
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
   Y ((A,B'),m)∈H.outside→H.flow.eval s (Y ((A,B'),m))=Y ((Real.exp (κ*s)*A,Real.exp (-(κ*s))*B'),p)) ∧ sameOriginalFiniteSharpAtlas H Y κ:=by
 classical
 obtain ⟨ch,h,a,man,hp,ag,kp,smooth,bal,full,positive,globalMove⟩:=
   the_whole_attained_counted_material_reference_has_its_own_smooth_signed_boost_chart_with_both_original_physical_null_legs_the_true_positive_angular_block_and_the_stationary_return_germ_across_both_axes R x xR c φ emb kc kn B D reg T tp period
 let X:=H.originalPhysicalSeparatedDoubleSurface
 letI:ChartedSpace (ℝ×ℝ) X:=ch
 letI:IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ X:=man
 let K:TopologicalSpace.Opens X:=⟨range φ,emb.isOpen_range⟩
 letI:CompactSpace (↥K):=isCompact_iff_compactSpace.mp kc
 refine ⟨ch,h,a,man,hp,ag,kp,smooth,bal,full,positive,globalMove,?_⟩
 apply actualFiniteTube H _ T a _ ag
 · intro i;exact (full i).1.mono (fun z h=>by obtain ⟨W,_,_,hs,_⟩:=h;exact hs)
 · intro i;exact (full i).2.1.mono (fun _ h=>h.2)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_wholly_attained_original_counted_material_end_has_its_actual_null_normal_model_and_its_real_periodic_physical_fields_on_one_finite_angular_atlas_with_correct_uniform_errors_at_every_fixed_order
