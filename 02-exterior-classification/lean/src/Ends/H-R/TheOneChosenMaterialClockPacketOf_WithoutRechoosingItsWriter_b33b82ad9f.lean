import C30RSeatEndsEveryAngularPointOfTheSameGenuinelyPartialCountedComponentHasItsOwnPhysicalRindlerFieldChartAndAllTheTimeLevelsOfTheOneOriginalSaturatedClockAreUniformlyControlledR4
import C30RSeatEndsTheUnchangedPhysicalFiniteRindlerChartsHaveTheirTotallyGeodesicZeroSectionsAndANonzeroUniformTimelikeTimeLegInEveryExteriorStationaryTranslateOfTheirActualDeepTubeR2
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology WedgeEdge ClassificationInput Tod4 Tod3.RestHarmonic
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => RealAnglePlane
local notation "I₂" => 𝓘(ℝ,RealAnglePlane)
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

theorem the_fixed_measured_material_writer_of_this_partly_missing_counted_end_pays_both_original_fields_at_every_sharp_rindler_order_and_its_uniform_timelike_and_spacelike_geometry_on_the_same_full_angle
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    [ChartedSpace RealAnglePlane (edgeOf R.sectionSet)]
    [IsManifold I₂ ∞ (edgeOf R.sectionSet)]
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
    (U:Set (edgeOf R.sectionSet)) (bOrig:U→H.originalPhysicalSeparatedDoubleSurface)
    (Bpick:(x:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark x.val)
    (c:edgeComponents R.sectionSet) (D:PhysicalReferenceForOneOriginalMark R c)
    (mid:C30RTod5ActualMeasuredPartialMiddleTag R c U bOrig)
    (ord:∀y:edgeOf R.sectionSet,y∉doubleEdgeOf R→witnessedPhysicalAngularReader (fun z:edgeOf R.sectionSet=>z.val.point) y)
    (co:IsOpen c.val)(κ T a d:ℝ)(G:(ℝ×ℝ)×↥c.val→M)
    (kp:0<κ)(gt:1<a)(dp:0<d)(rate:κ=Real.log a/T)
    (ax:∀z:U,z.val∈c.val→let m:=bOrig z;let p:=m.val.point
         H.originalDoubleKillingLabel T m=m ∧ ∀u:ℝ,0<u→
           H.framePush T p ((Bpick m).gaugedOutgoing u)=a • (Bpick m).gaugedOutgoing u ∧
           H.framePush T p ((Bpick m).gaugedIncoming u)=a⁻¹ • (Bpick m).gaugedIncoming u)
    (inside:∀p∈truePositiveNormalSquare d,∀y,G (p,y)∈H.outside)
    (move:∀p∈truePositiveNormalSquare d,(a*p.1,p.2/a)∈truePositiveNormalSquare d→∀y,H.flow.eval T (G (p,y))=G ((a*p.1,p.2/a),y)) :
     let room:TopologicalSpace.Opens (edgeOf R.sectionSet):=⟨c.val,co⟩
     letI:ChartedSpace RealAnglePlane ↥c.val:=inferInstanceAs (ChartedSpace RealAnglePlane room)
     IsManifold I₂ ∞ ↥c.val→OriginalMeasuredPartialSectorReaders R c P k U bOrig Bpick T a D.P G →
      OriginalFiniteTrueAllTimeRindlerAtlas H G κ ∧ OriginalActualRindlerZeroSectionsAndUniformTimeLegOnTheSameTube H G κ:=by
  classical
  let E:=edgeOf R.sectionSet
  let C:=↥c.val
  let dom:TopologicalSpace.Opens E:=⟨c.val,co⟩
  letI:ChartedSpace Ω C:=inferInstanceAs (ChartedSpace Ω dom)
  dsimp only
  intro man pack
  letI:IsManifold I₂ ∞ C:=man
  obtain ⟨l,hl⟩:=c.property
  obtain ⟨_,kc,_⟩:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l
  letI:CompactSpace C:=isCompact_iff_compactSpace.mp (show IsCompact c.val from hl ▸ kc)
  suffices atlas:OriginalFiniteTrueAllTimeRindlerAtlas H G κ by
    exact ⟨atlas,the_same_compact_rindler_tube_including_its_actual_omitted_axis_limits_has_totally_geodesic_angular_zero_sections_and_one_true_uniform_timelike_time_leg_together_with_its_spacelike_time_levels H G κ T a d gt dp move atlas⟩
  apply one_original_compact_angle_with_these_actual_material_room_writers_has_a_finite_unified_width_both_fields_at_all_orders_and_uniform_all_time_mean_curvatures
  let Y:=C
  obtain ⟨cm,tag,tagging⟩:=mid
  obtain ⟨A,V,W,h,K,as,wo,wu,all,hp,compact,which,obs,Ur,write,arms,f,w,ws,view,defG⟩:=pack
  have brmk(x:Y)(wx:x∈W):x.val∈U:=wu (subset_closure wx)
  have ob(x:Y)(wx:x∈W):SameOriginalMaterialObserverLegReading H Bpick h (tag x):=by
    have e:tag x=bOrig ⟨x.val,brmk x wx⟩:=(tagging x (brmk x wx)).1
    apply obs
    exact (which (tag x)).2 ⟨x,subset_closure wx,brmk x wx,e.symm⟩
  have oneNamed(s:Bool)(x:Y)(sx:x∈A s):OriginalChargedRindlerPatchAt H G κ x:=by
    obtain ⟨vo,ordinary,vc,inv,reg⟩:=arms s
    let i₀:↥(V s):=⟨x.val,(as s).2 (subset_closure sx)⟩
    letI : Nonempty ↥(V s):=⟨i₀⟩
    let ν:↥(V s)→Y:=fun z=>⟨z.val,vc z.property⟩
    have nx:ν i₀=x:=rfl
    obtain ⟨ch,art,ss,sc,J,L,v,vs,vp,rms,exactWrite,_⟩:=
      each_named_registered_physical_arm_carries_the_true_smooth_cut_and_the_positive_four_dimensional_inverse_of_the_identical_corrected_event_writer
        R P k U bOrig s (V s) inv T a Bpick h
          (ν ⁻¹' (closure (A s)∩closure W)) (Ur s) (write s) reg
    letI:ChartedSpace Ω ↥(V s):=ch
    letI:IsManifold I₂ ∞ ↥(V s):=art
    have sameV(y:↥(V s)):y.val∉doubleEdgeOf R:=by
      intro z
      have hh:=ordinary y.val y.property
      have hop(Q:ClassificationInput (M:=M) (S:=S)):IsOpen (chronoFuture Q.g Q.timeDirection Q.saturatedEnd):=by
        apply isOpen_iff_mem_nhds.mpr
        rintro p ⟨z,hz,clock⟩
        exact Filter.mem_of_superset ((chronologyActualPoint_futureOpen Q.g Q.g_smooth Q.lorentz Q.timeDirection
          Q.direction_continuous Q.timelike_direction z).mem_nhds clock) (fun p hp=>⟨z,hz,hp⟩)
      cases s
      · have op:IsOpen (chronoPast H.g H.timeDirection H.saturatedEnd):=
          H.horizonTimeReverse_chronoFuture ▸ hop H.horizonTimeReverse
        have no:y.val.val.point∉H.HplusClosed:=fun j=>j.2 (op.interior_eq.symm ▸ hh.2)
        exact no z.1
      · have op:=hop H
        have no:y.val.val.point∉H.HminusClosed:=fun j=>j.2 (op.interior_eq.symm ▸ hh.2)
        exact no z.2
    let j:=vo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val:↥(V s)→E)
    have jv(z:↥(V s)):j z=z.val:=congrFun (vo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply _) z
    have ns:ContMDiff I₂ I₂ ∞ ν:=by
      apply (ContMDiff.subtypeVal_comp_iff (I:=I₂) (I':=I₂) dom ν).mp
      intro z
      have eq:(Subtype.val:Y→E)∘ν=ᶠ[𝓝 z]j:=Eventually.of_forall (fun u=>(jv u).symm)
      exact (the_genuine_ordinary_angular_immersion_of_either_original_arm_has_both_native_changes_to_the_same_measured_cut_reader
        R (V s) vo z (ord z.val (sameV z)) (ss z) (sc z)).1.congr_of_eventuallyEq eq
    have openν:IsOpenMap ν:=by
      intro O oo
      have e:ν '' O=(Subtype.val:Y→E) ⁻¹' (Subtype.val '' O):=by
        ext y
        constructor
        · rintro ⟨z,hz,rfl⟩
          exact ⟨z,hz,rfl⟩
        · rintro ⟨z,hz,eq⟩
          exact ⟨z,hz,Subtype.ext eq⟩
      rw [e]
      exact (vo.isOpenEmbedding_subtypeVal.isOpenMap _ oo).preimage continuous_subtype_val
    have emb:IsOpenEmbedding ν:=
      IsOpenEmbedding.of_continuous_injective_isOpenMap ns.continuous
        (fun _ _ h=>Subtype.ext (congrArg (Subtype.val:Y→E) h)) openν
    let idx:OriginalMixedNormalPatchIndex V:=some ⟨s,i₀⟩
    have lift(y:↥(V s)):originalMaterialOpenLift (Subtype.val:Y→E) (V s) i₀ (ν y)=y:=
      originalMaterialOpenLift_val (Subtype.val:Y→E) (V s) i₀ (ν y) y.property
    have registered:x∈originalMixedNormalPatchRoom (Subtype.val:Y→E) A W V Ur idx:=by
      change x∈A s∧originalMaterialOpenLift (Subtype.val:Y→E) (V s) i₀ x∈Ur s i₀
      refine ⟨sx,?_⟩
      rw [←nx,lift]
      exact (rms i₀).2
    let Z:Ω×↥(V s)→Ω×Y:=fun z=>(trueNormalFibreMove (Real.exp (-w (ν z.2))) z.1,ν z.2)
    have qC:Continuous (fun z:Ω×↥(V s)=>Real.exp (-w (ν z.2))):=
      Real.continuous_exp.comp (ws.continuous.comp (ns.continuous.comp continuous_snd)).neg
    have zc:Continuous Z:=
      ((qC.mul (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_snd.comp continuous_fst).div qC (fun _=>Real.exp_ne_zero _))).prodMk
          (ns.continuous.comp continuous_snd)
    have z0:Z (0,i₀)=(0,x):=by simp [Z,trueNormalFibreMove,nx]
    have qT:Tendsto Z (𝓝 (0,i₀)) (𝓝 (0,x)):=by
      have z:=zc.tendsto (0,i₀)
      rw [z0] at z
      exact z
    have same:∀ᶠ z:Ω×↥(V s) in 𝓝 (0,i₀),0<z.1.1→0<z.1.2→
      G (z.1,ν z.2)=write s i₀ (trueNormalFibreMove (Real.exp (-w (ν z.2))) z.1,z.2) :=by
      filter_upwards [qT.eventually (view idx x registered)] with z j ap bp
      have jp:=j (mul_pos (Real.exp_pos _) ap) (div_pos bp (Real.exp_pos _))
      change f (Z z)=write s i₀ ((Z z).1,originalMaterialOpenLift (Subtype.val:Y→E) (V s) i₀ (ν z.2)) at jp
      rw [lift] at jp
      exact (congrFun defG (z.1,ν z.2)).trans jp
    let j₀:=emb.toOpenPartialHomeomorph ν
    let θ₀:=chartAt Ω i₀
    let θ:=j₀.symm.trans θ₀
    have js:i₀∈j₀.source:=by change i₀∈(univ:Set ↥(V s));exact Set.mem_univ i₀
    have xeq:j₀ i₀=x:=(congrFun (emb.toOpenPartialHomeomorph_apply ν) i₀).trans nx
    have jr:j₀.symm x=i₀:=xeq ▸ j₀.left_inv js
    have belongs:x∈θ.source:=by
      change x∈j₀.target ∩ j₀.symm ⁻¹' θ₀.source
      refine ⟨xeq ▸ j₀.map_source js,?_⟩
      change j₀.symm x∈θ₀.source
      rw [jr]
      exact mem_chart_source Ω i₀
    have ctr:θ x=θ₀ i₀:=by change θ₀ (j₀.symm x)=_;rw [jr]
    have inv:((θ.symm:Ω→Y))=(fun u:Ω=>ν (θ₀.symm u)):=by
      funext u
      exact congrFun (emb.toOpenPartialHomeomorph_apply ν) (θ₀.symm u)
    have yes:=each_named_arm_of_the_same_partly_missing_counted_tube_has_its_true_all_order_rindler_pair_and_spacelike_time_levels_with_bounded_original_mean_curvature
      H G J (Real.log a/T) T i₀ (L i₀) s ν emb ns v vs vp w ws (write s i₀) (exactWrite i₀) same a d gt dp move
    refine ⟨θ,belongs,?_⟩
    rw [inv,ctr,rate]
    let gauge:Ω→ℝ:=fun u=>v (θ₀.symm u)*Real.exp (-w (ν (θ₀.symm u)))
    exact ⟨actualArmSpacetimeRead J (Real.log a/T) i₀ ∘ (L i₀).e ∘ (c30rTod5ReciprocalFermiCoordinate s gauge ∘ originalSeparatedFourRead),yes⟩
  intro y
  rcases all (mem_univ y) with ht|(hf|hm)
  · exact oneNamed true y ht
  · exact oneNamed false y hf
  · have patch:y∈originalMixedNormalPatchRoom (Subtype.val:Y→E) A W V Ur none:=hm
    have yes:=the_actual_attained_middle_of_the_same_partial_marked_tube_has_its_own_true_two_field_rindler_room_and_bounded_mean_curvature_in_every_stationary_translate
      R c U bOrig Bpick h hp tag W wo brmk tagging ob T a κ gt kp ax f G w ws defG y hm (view none y patch) d dp inside move
    exact ⟨chartAt Ω y,mem_chart_source Ω y,_,yes⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_fixed_measured_material_writer_of_this_partly_missing_counted_end_pays_both_original_fields_at_every_sharp_rindler_order_and_its_uniform_timelike_and_spacelike_geometry_on_the_same_full_angle
