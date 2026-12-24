import C30RSeatEndsTheGenuineMixedMaterialClockColumnForcesTheSameContinuousMarkedHeightToBeSmoothOnTheWholePositiveCountingStripAndSuppliesItsAngularSlopeR4
import C30RSeatEndsTheGenuinePurePhysicalReferencesOfBothTimeOrientationsAreFullyPaidInputsToTheOriginalGlobalStokesCountEvenForSpacelikeStationaryMotionR2
import C30RSeatEndsTheTruePositiveSignedMaterialFourFrameAndItsOriginalSectionGraphPayEveryGeometricReadOfTheSameNormalizedStokesTestAtEveryRepresentedSourcePointR5
open Set Filter Function MeasureTheory Topology
open scoped Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic Tod3.SpinClifford
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

set_option maxHeartbeats 1500000 in
/-- On one and the same physical mixed end, the positive material logarithm
pays the integral.  In particular the old section height can diverge at the
axis; its angular re-cut can have critical points there or at positive radius. -/
theorem the_one_true_mixed_logarithmic_tube_with_its_own_native_time_column_and_continuous_marked_section_pays_the_entire_normalized_stokes_test_on_each_smaller_original_strip
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {i:edgeComponents R.sectionSet}(D:PhysicalReferenceForOneOriginalMark R i)
 (ch:ChartedSpace (ℝ×ℝ) ↥i.val)(a:ℝ)(au:a≤D.use)(J:ℝ×(ℝ×↥i.val)→M) :
 let C:=↥i.val;let I:=𝓘(ℝ,ℝ×ℝ);let K:=𝓘(ℝ,LabelPlane)
 letI:ChartedSpace (ℝ×ℝ) C:=ch
 letI:MeasurableSpace C:=borel C
 letI:BorelSpace C:=⟨rfl⟩
 ∀α:ActualOriginalAngleMetricAtlas C,∀ν:Measure C, IsManifold I ∞ C →
  (∀l,ContMDiffOn I K ∞ (α.chart l) (α.chart l).source) →
  (∀l,ContMDiffOn K I ∞ (α.chart l).symm (α.chart l).target) →
  IsFiniteMeasure ν → (∀l,ν.restrict (α.chart l).source=(α.localMeasure l).restrict (α.chart l).source) →
  (∀l z,z∈(α.chart l).target→0<α.realDensity l z) →
  (∀s,∃φ:C≃ₜC,(∀y,φ y=D.P.eval s y) ∧ α.Isometry φ) →
  SamePhysicalReferenceChartCount D.P.eval α ν →
  ContMDiff (RModel.prod I) I ∞ (fun w:ℝ×C=>D.P.eval w.1 w.2) →
  ContinuousOn D.h {z|z.1∈Ioo (0:ℝ) a} →
  (∀z:↥(Ioo (0:ℝ) D.a)×C,z.1.val<a→(D.g z).val=J (z.1.val,D.h (z.1.val,z.2),z.2)) →
  (∀z:↥(Ioo (0:ℝ) D.a)×C,z.1.val<a→∃p:H.actualOutsideOpen,p.val=J (z.1.val,0,z.2) ∧ D.b z=H.actualOrbitProjection p) →
  (∀u∈Ioo (0:ℝ) a,∀t:ℝ,∀y:C,let L:=RModel.prod (RModel.prod I);let w:=(u,t,y)
     ∃f:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,w∈f.source ∧ J=ᶠ[𝓝 w] f ∧
       ContMDiffAt L STModel ∞ J w ∧ ContMDiffAt STModel L ∞ f.symm (J w)) →
  (∀u∈Ioo (0:ℝ) a,∀s (w:ℝ×C),J (u,w.1+s,D.P.eval s w.2)=H.flow.eval s (J (u,w))) →
  (∀u∈Ioo (0:ℝ) a,∀(t:ℝ)(y:C),let c:=fun s:ℝ=>J (u,s,y);FutureCausal H.g H.timeDirection (c t) (velocity c t)) →
  ∀r:↥(Ioo (0:ℝ) D.a),r.val<a→actualPositiveMaterialPricesForTheNormalizedSection R D r:=by
 classical
 intro C I K
 letI :ChartedSpace (ℝ×ℝ) C:=ch
 letI :MeasurableSpace C:=borel C
 letI :BorelSpace C:=⟨rfl⟩
 intro α ν man fw bk nf localν den iso law motion hc eg eb native act future
 letI :IsManifold I ∞ C:=man
 letI :ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
 letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
 obtain ⟨l,eq⟩:=i.property
 have good:=((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1
 letI :CompactSpace C:=isCompact_iff_compactSpace.mp (show IsCompact i.val from eq ▸ good)
 letI :SecondCountableTopology C:=ChartedSpace.secondCountable_of_sigmaCompact (ℝ×ℝ) (M:=C)
 have doc(u:ℝ)(hu:u∈Ioo (0:ℝ) a)(w:ℝ×C):J (u,w)∈H.outside:=by
   let y:=D.P.eval (-w.1) w.2
   let z:↥(Ioo (0:ℝ) D.a)×C:=(⟨u,hu.1,hu.2.trans_le (au.trans D.bound)⟩,y)
   obtain ⟨p,hp,_⟩:=eb z hu.2
   have a0:=act u hu w.1 (0,y)
   have e0:J (u,w.1,w.2)=H.flow.eval w.1 p.val:=by
      simpa only [zero_add,y,←D.P.add,add_neg_cancel,D.P.zero,hp] using a0
   exact e0.symm ▸ H.outside_stationary w.1 p.property
 have reg:=the_positive_logarithmic_material_clock_of_the_original_spacetime_gives_the_Geometric_section_height_its_native_smoothness_and_angular_velocity_on_its_own_original_end R D α a au J fw bk hc eg doc native (fun u hu t y=>Or.inl (future u hu t y))
 have hs(z:ℝ×C)(hz:z.1∈Ioo (0:ℝ) a):ContMDiffAt (RModel.prod I) RModel 1 D.h z:=(reg z hz).of_le (by simp)
 obtain ⟨_,vc,slope⟩:=the_true_angular_derivative_of_a_regular_positive_material_strip_is_continuous_without_a_zero_radius_height_extension D.h D.P.eval D.P.zero a motion hs
 let U:Set (ℝ×C):={z|z.1∈Ioo (0:ℝ) a}
 have opened:IsOpen U:=isOpen_Ioo.preimage continuous_fst
 have gc:ContinuousOn (fun z:ℝ×C=>J (z.1,D.h z,z.2)) U:=by
   intro z hz
   obtain ⟨_,_,_,js,_⟩:=native z.1 hz (D.h z) z.2
   let u:ℝ×C→ℝ×(ℝ×C):=fun x=>(x.1,D.h x,x.2)
   have us:ContinuousAt u z:=continuous_fst.continuousAt.prodMk ((hc.continuousAt (opened.mem_nhds hz)).prodMk continuous_snd.continuousAt)
   have jcont:ContinuousAt J (u z):=js.continuousAt
   have co:ContinuousAt (J ∘ u) z:=jcont.comp us
   exact co.continuousWithinAt
 intro r ra
 have rr:r.val<D.use:=ra.trans_le au
 let V:Set (ℝ×C):={z|z.1∈Ioo (0:ℝ) r.val}
 have op:IsOpen V:=isOpen_Ioo.preimage continuous_fst
 have incl:V⊆U:=fun z hz=>⟨hz.1,hz.2.trans ra⟩
 let x₀:=H.actualOrbitProjection (⟨R.nonempty.choose,R.nonempty.choose_spec⟩:R.sectionSet).val
 let b:=fun z:ℝ×C=>if hh:z.1∈Ioo (0:ℝ) D.a then D.b (⟨z.1,hh⟩,z.2) else x₀
 have wr(z:↥(Ioo (0:ℝ) D.a)×C):b (z.1.val,z.2)=D.b z:=dif_pos z.1.property
 have zero(z:ℝ×C)(hz:z∈V):∃p:H.actualOutsideOpen,p.val=J (z.1,0,z.2) ∧ b z=H.actualOrbitProjection p:=by
   let x:↥(Ioo (0:ℝ) D.a)×C:=(⟨z.1,hz.1,hz.2.trans r.property.2⟩,z.2)
   obtain ⟨p,hp,bp⟩:=eb x (incl hz).2
   exact ⟨p,hp,(wr x).trans bp⟩
 obtain ⟨G,h,v,gm,hm,vm,hc',vc',der,same⟩:=
   the_actual_continuous_material_graph_height_and_angular_slope_supply_their_own_Borel_section_and_scalar_writers_on_the_entire_positive_strip_of_the_real_count R i D r rr
     (fun z=>deriv (fun s:ℝ=>D.h (z.1,D.P.eval s z.2)) 0) _
     (hc.mono incl) (vc.mono incl) (gc.mono incl) (fun z rz=>eg z (rz.trans ra)) (fun z hz=>slope z (incl hz))
 have identified(z:ℝ×C)(hz:z∈V):h z=D.h z ∧ (G z).val.val=J (z.1,h z,z.2):=by
   let x:↥(Ioo (0:ℝ) D.a)×C:=(⟨z.1,hz.1,hz.2.trans r.property.2⟩,z.2)
   obtain ⟨g₁,h₁,_⟩:=same x hz.2
   exact ⟨h₁,(congrArg (Subtype.val:H.outside→M) g₁).trans ((eg x (incl hz).2).trans (congrArg (fun t=>J (z.1,t,z.2)) h₁.symm))⟩
 have hd(z:ℝ×C)(hz:z∈V):ContMDiffAt (RModel.prod I) RModel 1 h z:=(hs z (incl hz)).congr_of_eventuallyEq
   ((op.eventually_mem hz).mono (fun y hy=>(identified y hy).1))
 refine ⟨ch,α,ν,b,G,h,v,wr,nf,law,gm,hm,vm,localν,iso,motion,fw,bk,den,hc',vc',der,?_,?_,?_⟩
 · intro z hz;exact ⟨(same z hz).1,(same z hz).2.1⟩
 · exact the_same_smooth_material_zero_clock_gives_the_true_signed_counting_test_its_frozen_receiving_map_in_every_registered_angular_room H α r.val J b bk
     (fun z hz=>(native z.1 (incl hz) 0 z.2).choose_spec.2.2.1) zero
 · intro q B A O oo atls e kt T capture
   apply a_real_stationary_material_tube_with_its_actual_old_section_height_and_physical_clock_sign_pays_every_local_four_frame_of_the_same_registered_normalized_R20_test R D r rr q B A O oo atls e kt α b T G h v J 1 (by norm_num) fw bk wr
     (fun z hz=>⟨(same z hz).1,(same z hz).2.1⟩) zero (fun z hz=>(identified z hz).2)
     (fun u hu=>doc u ⟨hu.1,hu.2.trans ra⟩)
     (fun u hu s w=>by simpa only [one_mul] using act u ⟨hu.1,hu.2.trans ra⟩ s w)
     motion hd der (fun u hu=>native u ⟨hu.1,hu.2.trans ra⟩) _ capture
   intro z hz j w js axis
   have n:=native z.1 (incl hz) (h z) z.2
   have line:ContMDiffAt RModel (RModel.prod (RModel.prod I)) ∞ (fun s:ℝ=>(z.1,s,z.2)) (h z):=
     contMDiffAt_const.prodMk (contMDiffAt_id.prodMk contMDiffAt_const)
   have smooth:ContMDiffAt RModel STModel ∞ (fun s:ℝ=>J (z.1,s,z.2)) (h z):=n.choose_spec.2.2.1.comp (h z) line
   apply Or.inr
   simpa only [one_smul] using the_true_future_time_velocity_of_the_original_material_clock_is_its_positive_signed_column_in_any_entered_four_frame j w (h z) (fun s:ℝ=>J (z.1,s,z.2)) js smooth axis (future z.1 (incl hz) (h z) z.2)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_one_true_mixed_logarithmic_tube_with_its_own_native_time_column_and_continuous_marked_section_pays_the_entire_normalized_stokes_test_on_each_smaller_original_strip
