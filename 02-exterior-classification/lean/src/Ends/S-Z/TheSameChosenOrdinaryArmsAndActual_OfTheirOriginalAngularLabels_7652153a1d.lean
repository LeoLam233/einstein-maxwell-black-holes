import C30RSeatEndsTheGenuinePositiveOpenFourDimensionalInversesSurviveTheOriginalOpenAngularRelabellingAndTheOppositeGaugeOnBothNormalAxesWithoutCreatingTheMissingVertexR2
import C30RSeatEndsEachOriginalArmOfThePartlyMissingEndHasOnlyOneMeetingOfItsTrueMaterialStationaryLogarithmWithTheClosedPhysicalSectionAtEverySufficientlySmallProductRadiusR3
import C30RSeatEndsEveryPartlyMissingComponentOfTheActualOriginalProperDegreeSectionHasOneUniformPositiveWidthAndAUniqueContinuousMaterialHeightOverItsEntireTrueAngularBodyExhaustingAllSeparatedCutLabelsR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Consume the actual Fermi writers already chosen on the named arm of this
particular end. The ambient old section does not have to be transverse to T. -/
theorem the_actual_registered_arm_inverse_on_its_genuine_open_quadrant_survives_in_the_same_whole_angular_material_reference
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
 (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
 (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)(up:Bool)(V:Set (edgeOf R.sectionSet))
 (vc:V⊆c.val)(vo:IsOpen V)(inv:∀s y,y∈V→P s y∈V)(T a:ℝ)(D:↥V→Set ↥V)(write:↥V→Ω×↥V→M)
 (src:ActualNamedPositiveProductRadiusCutWithItsLiteralRegisteredReaders R P k U b up V inv T a D write)
 (f:Ω×↥c.val→M)(i:V)(glued:∀ᶠ z:Ω×↥V in 𝓝 (0,i),0<z.1.1→0<z.1.2→f (z.1,⟨z.2.val,vc z.2.property⟩)=write i z):
 OriginalPositiveQuadrantRoomGerm f (⟨i.val,vc i.property⟩:↥c.val):=by
 classical
 obtain ⟨ch,man,V₀,J,t₀,pack,v,vsm,vp,room,reg,sm,ts,rp,j0,move,side,all⟩:=src
 letI :ChartedSpace Ω V:=ch
 letI :IsManifold 𝓘(ℝ,Ω) ∞ V:=man
 let incl:↥V→↥c.val:=fun y=>⟨y.val,vc y.property⟩
 have inc:Continuous incl:=continuous_subtype_val.subtype_mk _
 have ie:Topology.IsOpenEmbedding incl:=by
   apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap inc (fun x y h=>Subtype.ext (congrArg (Subtype.val:↥c.val→_) h))
   intro O oo
   have eq:incl '' O=(Subtype.val:↥c.val→_) ⁻¹' ((Subtype.val:↥V→_) '' O):=by
     ext y;constructor
     · rintro ⟨x,h,rfl⟩;exact ⟨x,h,rfl⟩
     · rintro ⟨x,h,hv⟩;exact ⟨x,h,Subtype.ext hv⟩
   rw [eq];exact (vo.isOpenMap_subtype_val O oo).preimage continuous_subtype_val
 let Ψ:=fun z:Ω×↥V=>actualArmSpacetimeRead J (Real.log a/T) i ((pack i).e (nativeArmNormalCoord i z))
 have wr:∀ᶠ z:Ω×↥V in 𝓝 (0,i),0<z.1.1→0<z.1.2→f (z.1,incl z.2)=(Ψ∘actualOrientedArmNormalPair up v) z:=by
   filter_upwards [glued] with z h using fun p q=>(h p q).trans (reg i z)
 have native:OriginalPositiveQuadrantRoomGerm Ψ i:=each_registered_normal_fermi_writer_of_an_original_ordinary_arm_has_an_open_actual_spacetime_inverse_everywhere_on_its_positive_quadrant_near_the_central_angle H J (Real.log a/T) T i (pack i)
 exact open_labels_of_one_actual_mark_expand_a_true_positive_physical_inverse_to_the_entire_original_angular_label_germ incl ie i f _ wr (the_true_original_open_spacetime_inverses_are_preserved_by_opposite_angular_gauges_and_swapping_the_two_positive_arms up v vsm.continuous vp Ψ i native)

theorem the_actual_observed_middle_open_angular_inclusion_preserves_the_positive_room_germs_of_the_very_same_original_mixed_material_writer
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
 (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
 (W:Set ↥c.val)(wo:IsOpen W)(wu:W⊆Subtype.val ⁻¹' U)
 (ie:Topology.IsOpenEmbedding (fun m:↥W=>b ⟨m.val.val,wu m.property⟩))
 (f:Ω×↥c.val→M)(read:∀y∈W,∀ᶠ z:Ω×↥c.val in 𝓝 (0,y),0<z.1.1→0<z.1.2→f z=partialMaterialMiddleFlight R c U b B h z):
 let X:=H.originalPhysicalSeparatedDoubleSurface;let i:=fun m:↥W=>b ⟨m.val.val,wu m.property⟩
 let phase:=originalCornerNormalPhase (fun m:X=>m.val.point) (fun m=>(B m).gaugedOutgoing (h m)) (fun m=>(B m).gaugedIncoming (h m))
 let J:=fun z:ℝ×ℝ×X=>H.actualExpBase (phase z.2.2 z.1 z.2.1)
 (∃δ>0,∀m:↥W,∀a b:ℝ,|a|<δ→|b|<δ→MaterialRoomAt J (a,b,i m))→
 ∀y∈W,OriginalPositiveQuadrantRoomGerm f y:=by
 intros X i phase J sq y yw
 let m:↥W:=⟨y,yw⟩
 obtain ⟨δ,dp,box⟩:=sq
 let R₀:=fun z:Ω×↥W=>J (z.1.1,z.1.2,i z.2)
 have pay:=a_reached_material_body_with_an_open_original_angular_foot_has_its_positive_physical_four_coordinate_inverses_in_the_actual_label_not_only_in_the_ambient_corner i ie J δ dp box m
 let incl:=fun z:Ω×↥W=>(z.1,z.2.val)
 have tr:Tendsto incl (𝓝 (0,m)) (𝓝 (0,y)):=((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt).tendsto
 apply open_labels_of_one_actual_mark_expand_a_true_positive_physical_inverse_to_the_entire_original_angular_label_germ (Subtype.val:↥W→_) wo.isOpenEmbedding_subtypeVal m f R₀ _ pay
 filter_upwards [tr.eventually (read y yw)] with z h
 intro ap bp
 have real:=h ap bp
 have hv:z.2.val.val∈U:=wu z.2.property
 exact real.trans (by change partialMaterialMiddleFlight R c U b B _ (z.1,z.2.val)=_;simp only [partialMaterialMiddleFlight,dif_pos hv];rfl)

theorem compact_true_positive_quadrant_inverse_germs_supply_one_uniform_positive_diagonal_of_the_original_balanced_material_reference
 {C:Type*}[TopologicalSpace C][CompactSpace C](f:Ω×C→M)(w:C→ℝ)(wc:Continuous w)
 (reg:∀y,OriginalPositiveQuadrantRoomGerm f y):
 let G:=fun z:Ω×C=>f (trueNormalFibreMove (Real.exp (-w z.2)) z.1,z.2)
 ∃δ>0,∀r∈Ioo (0:ℝ) δ,∀y: C,MaterialRoomAt G ((r,r),y):=by
 classical
 intro G
 let ρ:=fun y:C=>Real.exp (-w y)
 have pc:Continuous ρ:=Real.continuous_exp.comp wc.neg
 have same(z:Ω×C):G z=(f∘actualOrientedArmNormalPair true ρ) z:=by
   change f ((ρ z.2*z.1.1,z.1.2/ρ z.2),z.2)=_
   simp [actualOrientedArmNormalPair,div_eq_mul_inv,mul_comm (ρ z.2)]
 have gr(y:C):OriginalPositiveQuadrantRoomGerm G y:=original_positive_quadrant_written_germ_congr _ _ y (Eventually.of_forall (fun z _ _=>same z)) (the_true_original_open_spacetime_inverses_are_preserved_by_opposite_angular_gauges_and_swapping_the_two_positive_arms true ρ pc (fun _=>Real.exp_pos _) f y (reg y))
 let good:Set (ℝ×C):={z|0<z.1→MaterialRoomAt G ((z.1,z.1),z.2)}
 have germ(y:C):good∈𝓝 ((0:ℝ),y):=by
   have K:Tendsto (fun z:ℝ×C=>((z.1,z.1),z.2)) (𝓝 (0,y)) (𝓝 ((0:Ω),y)):=((continuous_fst.prodMk continuous_fst).prodMk continuous_snd).continuousAt.tendsto
   filter_upwards [K.eventually (gr y)] with z h using fun p=>h p p
 have inside:({(0:ℝ)}:Set ℝ)×ˢ(univ:Set C)⊆interior good:=by
   rintro ⟨r,y⟩ ⟨hz,_⟩;change r=0 at hz;subst r;exact mem_interior_iff_mem_nhds.mpr (germ y)
 obtain ⟨I,V,io,_,iz,all,body⟩:=generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior inside
 obtain ⟨δ,dp,small⟩:=Metric.mem_nhds_iff.mp (io.mem_nhds (iz (mem_singleton (0:ℝ))))
 refine ⟨δ,dp,?_⟩
 intro r rr y
 have smallr:r∈I:=small (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos rr.1] using rr.2)
 exact (show (r,y)∈good from interior_subset (body ⟨smallr,all (mem_univ y)⟩)) rr.1
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_registered_arm_inverse_on_its_genuine_open_quadrant_survives_in_the_same_whole_angular_material_reference
#print axioms EMClassification.C30RSeatEnds.the_actual_observed_middle_open_angular_inclusion_preserves_the_positive_room_germs_of_the_very_same_original_mixed_material_writer
#print axioms EMClassification.C30RSeatEnds.compact_true_positive_quadrant_inverse_germs_supply_one_uniform_positive_diagonal_of_the_original_balanced_material_reference
