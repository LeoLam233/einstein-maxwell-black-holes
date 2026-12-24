import C30RSeatEndsTheActuallyNormalizedOrdinaryGeneratorAndItsTrueEinsteinMaxwellTaylorRoomOwnOnePositiveCountingPacketWithTheLiteralSamePhysicalZeroTimeWriterAndNativeLogRadius
import C30RSeatEndsThePhysicalInverseRadialSlotOfANormalizedGaussianOrdinaryEndIsTwoKappaTimesItsOwnRadiusWithUniformQuadraticRemainderForEveryMaterialTimeAndNegativeGravityWouldMakeItTimelikeR3
import C30RSeatEndsAnActualMaterialRadialCoordinateWithNegativeInverseMetricSlotHasTheTrueTimelikeGradientOfThatVeryRadiusInItsOriginalSpacetimeGermR3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]




/-- A hypothetical negative gravity would make the differential of the
one quotient radius genuinely timelike on all original angles and on
all noncompact material times, at one uniform positive depth. -/
theorem a_negative_constant_gravity_of_this_actual_periodic_normalized_ordinary_end_makes_its_single_material_radius_timelike_on_one_whole_uniform_angular_collar_for_all_times
 {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T κ:ℝ)(tp:0<T)(bad:κ<0)(D:PhysicalReferenceForOneOriginalMark R c)
 (ch:ChartedSpace (ℝ×ℝ) ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ)
 (ρ:M→ℝ)(r₀:ℝ)(r₀p:0<r₀):
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 (∀r∈Ioo (0:ℝ) r₀,∀s:ℝ,∀y:↥c.val,ρ (J r (s,y))=r)→
 ∃v>0,v≤r₀ ∧ ∀r∈Ioo (0:ℝ) v,∀s:ℝ,∀y:↥c.val,
   let p:=J r (s,y)
   ContMDiffAt STModel RModel ∞ ρ p ∧
   ∃W:TVec p,(∀a,mfderiv STModel RModel ρ p a=H.g p W a) ∧ H.g p W W<0:=by
 classical
 letI :ChartedSpace (ℝ×ℝ) ↥c.val:=ch
 intro Q J read
 let C:=↥c.val
 letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
 obtain ⟨l,cl⟩:=c.property
 have cK:IsCompact c.val:=cl ▸ ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1
 letI :CompactSpace C:=isCompact_iff_compactSpace.mp cK
 let good:Set (ℝ×C):={q|0<q.1→∀t:ℝ,let p:=J q.1 (t,q.2)
     ContMDiffAt STModel RModel ∞ ρ p ∧ ∃W:TVec p,(∀a,mfderiv STModel RModel ρ p a=H.g p W a) ∧ H.g p W W<0}
 have localGood(y:C):good∈𝓝 ((0:ℝ),y):=by
   let E:=ℝ×(ℝ×(ℝ×ℝ))
   let e:=chartAt (ℝ×ℝ) y
   let X:=fun z:E=>J z.1 (z.2.1,e.symm z.2.2)
   let K:=actualSingleNullCollarRead;let Y:=X∘K
   let L:=fun v:E=>v.2.1 • eAxis 0+v.1 • eAxis 1+v.2.2.1 • eAxis 2+v.2.2.2 • eAxis 3
   have kl(v:E):K (L v)=v:=by ext <;> simp [K,L,actualSingleNullCollarRead,eAxis,axisRead]
   obtain ⟨O,oo,bO,_,δ,dp,field,_,_⟩:=model.1 y
   obtain ⟨a,ap,within,η,ep,ed,B,_,price⟩:=
     the_true_inverse_radial_metric_slot_on_the_whole_time_source_has_its_uniform_quadratic_remainder_and_strictly_negative_sign_in_negative_surface_gravity H X κ T (orientedStationaryTime up T) δ O tp dp oo (e y) bO field
   let A:=e.source∩e ⁻¹' (Metric.ball (e y) a)
   have ao:IsOpen A:=e.isOpen_inter_preimage Metric.isOpen_ball
   have ay:y∈A:=⟨mem_chart_source _ _,Metric.mem_ball_self ap⟩
   have shy:∀ᶠ q:ℝ×C in 𝓝 ((0:ℝ),y),q.2∈A:=(continuous_snd.tendsto ((0:ℝ),y)).eventually (ao.mem_nhds ay)
   have short:∀ᶠ q:ℝ×C in 𝓝 ((0:ℝ),y),q.1<min r₀ η:=(continuous_fst.tendsto ((0:ℝ),y)).eventually (Iio_mem_nhds (lt_min r₀p ep))
   filter_upwards [shy,short] with q qa qr
   intro pos t
   let z:=L (q.1,t,e q.2)
   have kz:K z=(q.1,t,e q.2):=kl _
   have pt:Y z=J q.1 (t,q.2):=by change J (K z).1 ((K z).2.1,e.symm (K z).2.2)=_;rw [kz,e.left_inv qa.1]
   let S:=K ⁻¹' (Ioo (-δ) δ ×ˢ ((univ:Set ℝ)×ˢO))
   have rz:(K z).1∈Ioo (0:ℝ) η:=by rw [kz];exact ⟨pos,qr.trans_le (min_le_right _ _)⟩
   have za:(K z).2.2∈Metric.ball (e y) a:=by rw [kz];exact qa.2
   have zs:z∈S:=⟨⟨(neg_lt_zero.mpr dp).trans rz.1,rz.2.trans_le ed⟩,mem_univ _,within (Metric.ball_subset_closedBall za)⟩
   obtain ⟨field0,_,_,_,_⟩:=field
   obtain ⟨_,_,_,reg,_,_,_,_,eqn,_⟩:=field0
   have rpos:(K z).1∈Ioo (0:ℝ) r₀:=by rw [kz];exact ⟨pos,qr.trans_le (min_le_left _ _)⟩
   have rc:Continuous (fun x:SpaceTimeModel=>(K x).1):=continuous_fst.comp K.continuous
   have idr:(axisRead 1:SpaceTimeModel→ℝ)=ᶠ[𝓝 z](ρ∘Y):=by
     filter_upwards [(rc.tendsto z).eventually (isOpen_Ioo.mem_nhds rpos)] with x hx
     exact (read (K x).1 hx (K x).2.1 (e.symm (K x).2.2)).symm
   have unit:IsUnit ((restMassActualNativeSpacetimeTensorPull Y H.g z).det):=isUnit_iff_ne_zero.mpr (eqn z zs).1.ne
   obtain ⟨sm,W,rep,norm⟩:=the_inverse_radial_slot_of_the_physical_writer_is_the_genuine_squared_length_of_the_actual_spacetime_radial_gradient_on_its_own_open_material_germ H Y z ρ (reg z zs).1 idr unit
   rw [←pt]
   exact ⟨sm,W,rep,norm.trans_lt ((price z rz za).2 bad)⟩
 have whole:({0}:Set ℝ)×ˢ (univ:Set C)⊆interior good:=by
   rintro ⟨r,y⟩ ⟨hr,_⟩
   obtain rfl:r=0:=hr
   exact mem_interior_iff_mem_nhds.mpr (localGood y)
 obtain ⟨U,V,uo,_,uz,vx,inc⟩:=generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior whole
 obtain ⟨a,ap,ball⟩:=Metric.mem_nhds_iff.mp (uo.mem_nhds (uz (mem_singleton (0:ℝ))))
 refine ⟨min a r₀,lt_min ap r₀p,min_le_right _ _,?_⟩
 intro r hr t y
 have inB:r∈Metric.ball (0:ℝ) a:=by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr.1] using hr.2.trans_le (min_le_left _ _)
 have ok:(r,y)∈good:=interior_subset (inc ⟨ball inB,vx (mem_univ y)⟩)
 exact ok hr.1 t
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_negative_constant_gravity_of_this_actual_periodic_normalized_ordinary_end_makes_its_single_material_radius_timelike_on_one_whole_uniform_angular_collar_for_all_times
