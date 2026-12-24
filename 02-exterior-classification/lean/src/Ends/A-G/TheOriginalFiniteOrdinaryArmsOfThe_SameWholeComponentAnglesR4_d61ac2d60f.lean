import C30RSeatEndsTheFixedFiniteFermiProductRootHasALocalPhysicalLeftReadingOfItsPositiveRadiusAndItsOriginalAngularMarkAtEverySufficientlySmallAxialBaseWithoutBoundingItsLogTime
import C30RSeatEndsTheActualPhysicalOrdinaryGraphOnThePartlyMissingComponentCanUseAnySufficientlySmallPositiveFiniteAxialBaseOfItsUnchangedFermiReaderWhileRetainingItsExactUnboundedBalancedRecutR2
import C30RSeatEndsTrueLocalLeftReadingsOfTheMaterialRecutsOnPositiveHalfRoomsGlueToOneGlobalInjectiveSourceOfTheOriginalMarkedComponentUsingTheActualSeparatedEdgeContactsR3
import C30RSeatEndsTheExactFiniteAxisGaussianNormalPointIsReadInTheSameBalancedWholeComponentAtItsOriginalAngularLabelWithoutAnyIndependentChangeOfGaugeOrClockR4
import C30RSeatEndsAnExhaustiveFinitePhysicalSectionGraphInAnOriginalAngleChartGivesTheSameTruePositiveRadiusGraphAndItsFullSelectedBulkGermInTheWholeComponentAngleR2
open Set Filter Function Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput WedgeEdge Tod4
noncomputable section
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem sameAngularPeriodAtEitherIntegerClock {C:Type*}(F:StationaryFlow C)(T:ℝ)(up:Bool)
 (fixed:∀y,F.eval T y=y)(m:ℕ)(y:C):F.eval (-(m:ℝ)*orientedStationaryTime up T) y=y:=by
 have neg(x:C):F.eval (-T) x=x:=calc
  F.eval (-T) x=F.eval (-T) (F.eval T x):=by rw [fixed]
  _=F.eval (-T+T) x:=(F.add _ _ _).symm
  _=x:=by rw [neg_add_cancel,F.zero]
 have one(x:C):F.eval (-(orientedStationaryTime up T)) x=x:=by
  cases up
  · simpa only [orientedStationaryTime,Bool.false_eq_true,if_false,neg_neg] using fixed x
  · exact neg x
 induction m with
 | zero=>simp [F.zero]
 | succ j ih=>
   rw [show -(↑(j+1):ℝ)*orientedStationaryTime up T= -(orientedStationaryTime up T)+ (-(j:ℝ)*orientedStationaryTime up T) by push_cast;ring,F.add,ih,one]

/-- The chosen positive arm is not a substitute end.  Its old section, its
coordinate inverse and the global moving diagonal are read in the same
stationary spacetime and at the same labelled finite point. -/
theorem the_actual_finite_ordinary_arms_of_the_partly_missing_original_component_have_genuine_locally_injective_positive_material_section_patches_in_the_original_marked_full_component_angular_coordinates
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
 (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
 (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)(up:Bool)(V:Set (edgeOf R.sectionSet))
 (vc:V⊆c.val)(vo:IsOpen V)(inv:∀s y,y∈V→P s y∈V)(T a:ℝ)(kp:0<Real.log a/T)(D:↥V→Set ↥V)(write:↥V→Ω×↥V→M)
 (src:ActualNamedPositiveProductRadiusCutWithItsLiteralRegisteredReaders R P k U b up V inv T a D write)
 (F:StationaryFlow ↥c.val)(period:∀y,F.eval T y=y)(f:Ω×↥c.val→M)(w:↥c.val→ℝ)(wc:Continuous w)(d:ℝ)(dp:0<d)
 (i:V)(glued:∀ᶠ z:Ω×↥V in 𝓝 (0,i),0<z.1.1→0<z.1.2→f (z.1,⟨z.2.val,vc z.2.property⟩)=write i z):
 let κ:=Real.log a/T;let price:=fun y:↥c.val=>Real.exp (-w y)
 let G:=fun z:Ω×↥c.val=>f (trueNormalFibreMove (price z.2) z.1,z.2)
 (∀n∈truePositiveNormalSquare d,∀y:↥c.val,let r:=Real.sqrt (n.1*n.2);let t:=Real.log (n.1/r)/κ
   0<r ∧ r<d ∧ G (n,y)=H.flow.eval t (G ((r,r),F.eval (-t) y)))→
 OriginalLocallyInjectivePositiveMaterialSectionAt H R.sectionSet F G ⟨i.val,vc i.property⟩:=by
 classical
 intro κ price G each
 obtain ⟨ch,man,V₀,J,t₀,pack,v,vsm,vp,room,reg,sm,ts,rp,j0,move,side,all⟩:=src
 letI :ChartedSpace Ω V:=ch
 letI :IsManifold 𝓘(ℝ,Ω) ∞ V:=man
 let y:↥c.val:=⟨i.val,vc i.property⟩
 let ι:↥V→↥c.val:=fun t=>⟨t.val,vc t.property⟩
 let Q:=originalMaterialOpenLift (C:=↥c.val) Subtype.val V i
 let e:=chartAt Ω i
 let u:=e i
 let enc:=fun z:↥c.val=>e (Q z)
 let lbl:=fun p:Ω=>ι (e.symm p)
 have ci:Continuous ι:=continuous_subtype_val.subtype_mk _
 have Vroom:IsOpen ((Subtype.val:↥c.val→edgeOf R.sectionSet) ⁻¹' V):=vo.preimage continuous_subtype_val
 have sr:i∈e.source:=mem_chart_source Ω i
 have ut:u∈e.target:=e.map_source sr
 have inv₀(z:↥c.val)(h:z.val∈V):Q z=(⟨z.val,h⟩:V):=originalMaterialOpenLift_val Subtype.val V i z h
 have qC(z:↥c.val)(h:z.val∈V):ContinuousAt Q z:=by
   change Tendsto Q (𝓝 z) (𝓝 (Q z));rw [inv₀ z h]
   exact originalMaterialOpenLift_tendsto Subtype.val continuous_subtype_val V vo i z h
 have qi:Q y=i:=inv₀ y i.property
 have xu:enc y=u:=by change e (Q y)=e i;rw [qi]
 have yc:ContinuousAt lbl u:=ci.continuousAt.comp (f:=e.symm) (e.symm.continuousAt ut)
 have ey:lbl u=y:=by change ι (e.symm (e i))=y;rw [e.left_inv sr]
 have near:∀ᶠ z in 𝓝 y,ContinuousAt enc z ∧ lbl (enc z)=z:=by
   have ys:Q y∈e.source:=qi.symm ▸ sr
   have vg:((Subtype.val:↥c.val→_) ⁻¹' V)∈𝓝 y:=Vroom.mem_nhds i.property
   filter_upwards [vg,(qC y i.property).eventually (e.open_source.mem_nhds ys)] with z hz inChart
   refine ⟨(e.continuousAt inChart).comp (f:=Q) (qC z hz),?_⟩
   change ι (e.symm (e (Q z)))=z
   rw [e.left_inv inChart,inv₀ z hz]
 have back:∀ᶠ a in 𝓝 u,enc (lbl a)=a:=by
   filter_upwards [e.open_target.mem_nhds ut] with a ha
   change e (Q (ι (e.symm a)))=a
   have eq:Q (ι (e.symm a))=e.symm a:=inv₀ _ (e.symm a).property
   rw [eq,e.right_inv ha]
 have pc:Continuous price:=Real.continuous_exp.comp wc.neg
 have pp(j:↥c.val):0<price j:=Real.exp_pos _
 let vloc:=fun p:Ω=>v (e.symm p)*price (lbl p)
 obtain ⟨lp,ls,read⟩:=the_signed_finite_normal_reader_of_a_named_gaussian_arm_is_the_single_balanced_material_reader_on_the_whole_component_with_the_same_angular_coordinate_inverse
   J κ T i (pack i) ι ci up v vsm.continuous vp f price pc pp (write i) (reg i) glued
 obtain ⟨ref,roots⟩:=all i
 obtain ⟨cap,cp,localInj⟩:=the_lifted_finite_axis_event_of_a_true_ordinary_Fermi_writer_has_a_left_read_of_the_radius_and_angle_on_its_positive_graph_at_all_sufficiently_small_axial_bases
   H V₀ J κ T (t₀ i) i (pack i) kp (rp (t₀ i) i) j0 (side (t₀ i) i)
 obtain ⟨m,h,small,h₀,hs,center,ct,clock,bulk⟩:=the_exhaustive_positive_ordinary_section_recut_on_the_same_balanced_clock_can_be_chosen_at_an_arbitrarily_small_true_finite_axis_of_the_chosen_Fermi_chart
   H R.sectionSet V₀ J κ T (orientedStationaryTime up T) (t₀ i) i cap cp (pack i) roots F G up d dp vloc ls lp lbl each (sameAngularPeriodAtEitherIntegerClock F T up period) read
 let aa:=Real.exp (κ*(t₀ i-(m:ℝ)*T))
 have time:Real.log aa/κ+(m:ℝ)*T=t₀ i:=by
   change Real.log (Real.exp (κ*(t₀ i-(m:ℝ)*T)))/κ+(m:ℝ)*T=t₀ i
   rw [Real.log_exp,mul_div_cancel_left₀ _ (show κ≠0 from kp.ne')];ring
 have ji:=localInj ((m:ℝ)*T) aa ⟨Real.exp_pos _,small⟩ time h h₀ hs.continuousAt
 apply an_actual_original_local_injective_material_section_patch_keeps_its_positive_source_injectivity_under_a_two_sided_read_of_the_original_label H R.sectionSet F G y u enc lbl xu (Filter.Eventually.self_of_nhds near).1 (near.mono fun _ h=>h.2) (fun z:ℝ×Ω=>(m:ℝ)*orientedStationaryTime up T+Real.log ((materialAxisReadIntoTheBalancedPair up (vloc z.2) (h (z.1^2,z.2),z.1^2/h (z.1^2,z.2))).1/z.1)/κ) _ ?_ ji
 filter_upwards [clock] with z hit
 intro pos
 obtain ⟨_,eq,q,eqp,inCut⟩:=hit pos
 exact ⟨eq,q,inCut,eqp⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_finite_ordinary_arms_of_the_partly_missing_original_component_have_genuine_locally_injective_positive_material_section_patches_in_the_original_marked_full_component_angular_coordinates
