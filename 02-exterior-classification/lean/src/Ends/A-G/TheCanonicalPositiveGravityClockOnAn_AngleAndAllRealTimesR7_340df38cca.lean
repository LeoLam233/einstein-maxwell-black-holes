import C30RSeatEndsANegativeGravityOnTheSameNormalizedOrdinaryGaussianEndForcesItsOwnPhysicalSpacetimeRadiusToHaveTimelikeGradientOnOneWholeDeepAngularCollarAtAllTimes
import C30RSeatEndsTheOriginalNormalizedGenuineStationaryClockHasInItsActualFourDimensionalWriterTheIdenticalMetricDualAndInverseQuadraticNormOfItsWrittenDifferentialR2
import C30RSeatEndsAtPositiveNormalizedGravityTheTrueCoRotatingLogarithmicClockOfTheGenuineOrdinaryPhysicalArmAndItsActualTimeVectorConvergeWithLinearRadiusErrorToTheirStrictAbsoluteTimelikeModelPricesR3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3 SpinClifford StationaryRicci ChartCovariance ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]




private theorem physical_clock_sign_smooth (up:Bool) (t:SpaceTimeModel→ℝ)(z:SpaceTimeModel)(h:ContDiffAt ℝ ∞ t z):
    ContDiffAt ℝ ∞ (fun x=>orientedStationaryTime up (t x)) z:=by cases up <;> first | exact h | exact h.neg

private theorem physical_clock_square_sign (up:Bool)(g:Matrix Ix4 Ix4 ℝ)(t:SpaceTimeModel→ℝ)(z:SpaceTimeModel):
   frameTwoEval g (chartPartial (fun x=>orientedStationaryTime up (t x)) z)
       (chartPartial (fun x=>orientedStationaryTime up (t x)) z)=frameTwoEval g (chartPartial t z) (chartPartial t z):=by
   cases up
   · have h:chartPartial (fun x=>orientedStationaryTime false (t x)) z= -(chartPartial t z):=by
       funext i;change fderiv ℝ (-t) z (eAxis i)= -fderiv ℝ t z (eAxis i);rw [fderiv_neg];rfl
     rw [h]
     simp [frameTwoEval,Matrix.mulVec,dotProduct,Finset.sum_neg_distrib]
   · rfl

private theorem one_actual_normalized_positive_room_pays_the_native_dual_square_for_any_true_spacetime_scalar_reading_its_log_time
 (H:ClassificationInput (M:=M) (S:=S))(X:(ℝ×(ℝ×(ℝ×ℝ)))→M)(κ T σ δ r₀:ℝ)(up:Bool)(τ:M→ℝ)(O:Set (ℝ×ℝ))
 (kp:0<κ)(tp:0<T)(dp:0<δ)(rp:0<r₀)(oo:IsOpen O)(b:ℝ×ℝ)(bo:b∈O)
 (field:OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H X κ T σ δ O)
 (read:∀r∈Ioo (0:ℝ) r₀,∀v y,τ (X (r,v,y))=orientedStationaryTime up (v-(2*κ)⁻¹*Real.log r))
 (η:ℝ)(hp:0<η):
 let K:=actualSingleNullCollarRead;let Y:=X∘K
 ∃a>0,∃w>0,∀z:SpaceTimeModel,axisRead 1 z∈Ioo (0:ℝ) w→(K z).2.2∈Metric.ball b a→
    ContMDiffAt STModel RModel ∞ τ (Y z) ∧ ∃v:TVec (Y z),
    (∀h,mfderiv STModel RModel τ (Y z) h=H.g (Y z) v h) ∧ |(2*axisRead 1 z/κ)*H.g (Y z) v v+1/κ^2|<η:=by
 intro K Y
 obtain ⟨a,ap,within,w,wp,ed,B,hB,price⟩:=
   a_positive_normalized_ordinary_physical_arm_itself_pays_the_strict_absolute_scaled_inverse_and_vector_prices_for_its_logarithmic_co_rotating_time_uniformly_on_all_material_times H X κ T σ δ O kp tp dp oo b bo field
 let θ:=fun x:SpaceTimeModel=>axisRead 0 x-(2*κ)⁻¹*Real.log (axisRead 1 x)
 let f:=fun x:SpaceTimeModel=>orientedStationaryTime up (θ x)
 have den:0<B+1:=add_pos_of_nonneg_of_pos hB zero_lt_one
 refine ⟨a,ap,min (min w r₀) (η/(B+1)),lt_min (lt_min wp rp) (div_pos hp den),?_⟩
 intro z rz za
 have cut:axisRead 1 z<min w r₀:=rz.2.trans_le (min_le_left _ _)
 have re:axisRead 1 z<w:=cut.trans_le (min_le_left _ _)
 have rpos:(K z).1∈Ioo (0:ℝ) r₀:=⟨rz.1,cut.trans_le (min_le_right _ _)⟩
 have rsmall:axisRead 1 z<η/(B+1):=rz.2.trans_le (min_le_right _ _)
 let S':=K ⁻¹' (Ioo (-δ) δ ×ˢ ((univ:Set ℝ)×ˢO))
 have zs:z∈S':=⟨⟨(neg_lt_zero.mpr dp).trans rz.1,re.trans_le ed⟩,mem_univ _,within (Metric.ball_subset_closedBall za)⟩
 obtain ⟨field0,_,_,_,_⟩:=field
 obtain ⟨_,_,_,reg,_,_,_,_,eqn,_⟩:=field0
 have rc:Continuous (fun x:SpaceTimeModel=>(K x).1):=continuous_fst.comp K.continuous
 have idr:f=ᶠ[𝓝 z](τ∘Y):=by
   filter_upwards [(rc.tendsto z).eventually (isOpen_Ioo.mem_nhds rpos)] with x hx
   exact (read (K x).1 hx (K x).2.1 (K x).2.2).symm
 have logsm:ContDiffAt ℝ ∞ (fun x:SpaceTimeModel=>Real.log (axisRead 1 x)) z:=
   (Real.contDiffAt_log.mpr rz.1.ne').comp z (axisRead 1).contDiff.contDiffAt
 have st:ContDiffAt ℝ ∞ θ z:=(axisRead 0).contDiff.contDiffAt.sub (contDiffAt_const.mul logsm)
 have unit:IsUnit ((restMassActualNativeSpacetimeTensorPull Y H.g z).det):=isUnit_iff_ne_zero.mpr (eqn z zs).1.ne
 obtain ⟨sm,v,rep,norm⟩:=the_material_coordinate_expression_of_a_true_physical_clock_gives_its_actual_smooth_spacetime_germ_and_the_identical_squared_norm_of_its_physical_metric_dual H Y z τ f (physical_clock_sign_smooth up θ z st) (reg z zs).1 idr unit
 refine ⟨sm,v,rep,?_⟩
 rw [norm,physical_clock_square_sign up _ θ z]
 have lim:(axisRead 1 z)*(B+1)<η:=(lt_div_iff₀ den).mp rsmall
 have less:B*(axisRead 1 z)<η:=(mul_lt_mul_of_pos_right (lt_add_one B) rz.1).trans ((mul_comm (B+1) (axisRead 1 z)) ▸ lim)
 exact ((price z ⟨rz.1,re⟩ za).2).trans_lt less

private theorem original_uniform_material_radius_of_a_compact_angle
 {C:Type*}[TopologicalSpace C][CompactSpace C](G:ℝ→C→Prop)
 (at_angle:∀y:C,∃A:Set C,IsOpen A ∧ y∈A ∧ ∃w>0,∀r∈Ioo (0:ℝ) w,∀z∈A,G r z):
 ∃w>0,∀r∈Ioo (0:ℝ) w,∀z,G r z:=by
 classical
 let good:Set (ℝ×C):={q|0<q.1→G q.1 q.2}
 have whole:({0}:Set ℝ)×ˢ (univ:Set C)⊆interior good:=by
   rintro ⟨r,y⟩ ⟨hr,_⟩
   obtain rfl:r=0:=hr
   obtain ⟨A,ao,ay,w,wp,out⟩:=at_angle y
   apply mem_interior_iff_mem_nhds.mpr
   have shy:∀ᶠ q:ℝ×C in 𝓝 ((0:ℝ),y),q.2∈A:=(continuous_snd.tendsto ((0:ℝ),y)).eventually (ao.mem_nhds ay)
   have short:∀ᶠ q:ℝ×C in 𝓝 ((0:ℝ),y),q.1<w:=(continuous_fst.tendsto ((0:ℝ),y)).eventually (Iio_mem_nhds wp)
   filter_upwards [shy,short] with q qa qr using fun pos=>out q.1 ⟨pos,qr⟩ q.2 qa
 obtain ⟨U,V,uo,_,uz,vx,inc⟩:=generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior whole
 obtain ⟨a,ap,ball⟩:=Metric.mem_nhds_iff.mp (uo.mem_nhds (uz (mem_singleton (0:ℝ))))
 refine ⟨a,ap,?_⟩
 intro r hr y
 have inB:r∈Metric.ball (0:ℝ) a:=by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr.1] using hr.2
 exact (show (r,y)∈good from interior_subset (inc ⟨ball inB,vx (mem_univ y)⟩)) hr.1

private theorem original_native_material_window_from_a_single_angular_chart_inequality
 {C Z:Type*} [TopologicalSpace C] (e:OpenPartialHomeomorph C (ℝ×ℝ))
 (y:C)(ey:y∈e.source)(J:ℝ→ℝ×C→Z)(G:ℝ→Z→Prop)(a w:ℝ)(ap:0<a)
 (price:∀z:SpaceTimeModel,axisRead 1 z∈Ioo (0:ℝ) w→
  (actualSingleNullCollarRead z).2.2∈Metric.ball (e y) a→
  G (axisRead 1 z) (J (actualSingleNullCollarRead z).1
   ((actualSingleNullCollarRead z).2.1,e.symm (actualSingleNullCollarRead z).2.2))):
 ∃A:Set C, IsOpen A ∧ y∈A ∧ ∀r∈Ioo (0:ℝ) w,∀y'∈A,∀t:ℝ,G r (J r (t,y')):=by
 let L:=fun v:ℝ×(ℝ×(ℝ×ℝ))=>v.2.1 • eAxis 0+v.1 • eAxis 1+v.2.2.1 • eAxis 2+v.2.2.2 • eAxis 3
 have kl(v:ℝ×(ℝ×(ℝ×ℝ))):actualSingleNullCollarRead (L v)=v:=by
   ext <;> simp [L,actualSingleNullCollarRead,eAxis,axisRead]
 refine ⟨e.source∩e ⁻¹' (Metric.ball (e y) a),e.isOpen_inter_preimage Metric.isOpen_ball,⟨ey,Metric.mem_ball_self ap⟩,?_⟩
 intro r hr y' hy t
 let z:=L (r,t,e y')
 have kz:actualSingleNullCollarRead z=(r,t,e y'):=kl _
 have rr:axisRead 1 z=r:=congrArg Prod.fst kz
 have within:(actualSingleNullCollarRead z).2.2∈Metric.ball (e y) a:=by rw [kz];exact hy.2
 have g:=price z (rr.symm ▸ hr) within
 simpa only [rr,kz,e.left_inv hy.1] using g

private theorem original_compact_true_angular_label
 {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
 (c:edgeComponents R.sectionSet):CompactSpace ↥c.val:=by
 letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
 obtain ⟨l,cl⟩:=c.property
 apply isCompact_iff_compactSpace.mp
 exact cl ▸ ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1

def original_positive_clock_price (H:ClassificationInput (M:=M) (S:=S))
 (τ:M→ℝ)(κ η r:ℝ)(p:M):Prop:=
 ContMDiffAt STModel RModel ∞ τ p ∧ ∃W:TVec p,(∀a,mfderiv STModel RModel τ p a=H.g p W a) ∧ |(2*r/κ)*H.g p W W+1/κ^2|<η

theorem the_same_original_positive_gravity_Gaussian_writer_realizes_the_actual_clock_dual_with_the_canonical_scaled_squared_length_uniformly_for_all_angles_and_times
 {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T κ:ℝ)(tp:0<T)(kp:0<κ)(D:PhysicalReferenceForOneOriginalMark R c)
 (ch:ChartedSpace (ℝ×ℝ) ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ)
 (τ:M→ℝ)(r₀:ℝ)(r₀p:0<r₀):
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 (∀r:ℝ,r∈Ioo (0:ℝ) r₀→∀s:ℝ,∀y:↥c.val,τ (J r (s,y))=orientedStationaryTime up (s-(2*κ)⁻¹*Real.log r))→
 ∀η:ℝ,0<η→
 ∃v:ℝ,0<v ∧ v≤r₀ ∧ ∀r:ℝ,r∈Ioo (0:ℝ) v→∀s:ℝ,∀y:↥c.val,
   original_positive_clock_price H τ κ η r (J r (s,y)):=by
 classical
 letI :ChartedSpace (ℝ×ℝ) ↥c.val:=ch
 intro Q J read η hη
 letI :CompactSpace ↥c.val:=original_compact_true_angular_label R c
 let G:=fun (r:ℝ)(y:↥c.val)=>∀t:ℝ,original_positive_clock_price H τ κ η r (J r (t,y))
 have localGood(y:↥c.val):∃A:Set ↥c.val,IsOpen A ∧ y∈A ∧ ∃w>0,∀r∈Ioo (0:ℝ) w,∀z∈A,G r z:=by
   let e:=chartAt (ℝ×ℝ) y
   let X:=fun z:ℝ×(ℝ×(ℝ×ℝ))=>J z.1 (z.2.1,e.symm z.2.2)
   obtain ⟨O,oo,bO,_,δ,dp,field,_,_⟩:=model.1 y
   have zr:∀r∈Ioo (0:ℝ) r₀,∀v z,τ (X (r,v,z))=orientedStationaryTime up (v-(2*κ)⁻¹*Real.log r):=
     fun r hr t z=>read r hr t (e.symm z)
   obtain ⟨a,ap,w,wp,out⟩:=one_actual_normalized_positive_room_pays_the_native_dual_square_for_any_true_spacetime_scalar_reading_its_log_time H X κ T (orientedStationaryTime up T) δ r₀ up τ O kp tp dp r₀p oo (e y) bO field zr η hη
   obtain ⟨A,ao,ay,out'⟩:=original_native_material_window_from_a_single_angular_chart_inequality e y (mem_chart_source _ _) J (original_positive_clock_price H τ κ η) a w ap out
   exact ⟨A,ao,ay,w,wp,out'⟩
 obtain ⟨v,vp,prod⟩:=original_uniform_material_radius_of_a_compact_angle G localGood
 refine ⟨min v r₀,lt_min vp r₀p,min_le_right _ _,?_⟩
 intro r hr t y
 exact prod r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ y t
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_original_positive_gravity_Gaussian_writer_realizes_the_actual_clock_dual_with_the_canonical_scaled_squared_length_uniformly_for_all_angles_and_times
