import TOD2_REALIZATION_MP_ACTUAL_ORIGINAL_FAR_NORMAL_AND_SAME_END_SHAPES_R13
import TOD2_REALIZATION_MP_ACTUAL_EXACT_NATIVE_END_INDUCED_AF_ASSEMBLY_R3
import TOD2_REALIZATION_MP_ACTUAL_SUBCUT_MARKED_FAR_GRAPH_IS_SAME_PHYSICAL_CARTESIAN_R2
import TOD2_REALIZATION_MP_ACTUAL_ORIGINAL_CUT_COMPACT_PART_AND_SAME_FAR_LABELS_R4
import TOD2_REALIZATION_MP_ACTUAL_CUT_CLOSURE_REAL_HALFSPACE_ATLAS_R10
import TOD2_REALIZATION_MP_ACTUAL_GLUED_SAME_STATIONARY_METRIC_AND_FARADAY_R5
import TOD2_REALIZATION_MP_ACTUAL_CARTESIAN_GENERATOR_SAME_TIMELIKE_COLUMN_R3
import TOD2_REALIZATION_ACTUAL_GLOBAL_HYPERBOLICITY_FROM_ORIGINAL_OPEN_EMBEDDING_R3
import TOD2_REALIZATION_ACTUAL_ROOTS_GIVE_SAME_EXTERIOR_FRONTIER_NONEMPTY_R2
import TOD2_REALIZATION_MP_ACTUAL_SAME_MARKED_AMBIENT_ORBIT_INNER_ENDS_R4
import TOD2_REALIZATION_MP_ACTUAL_FAR_AND_INNER_PUBLISHED_CHARGES_SAME_FIELD_R15
import TOD2_REALIZATION_MP_ACTUAL_PUBLISHED_REST_MASS_FROM_SAME_MARKED_FIELDS_R9
import TOD2_REALIZATION_MP_ACTUAL_PUBLISHED_ALL_ORIGINAL_LABELS_DEGENERATE_R3
import TOD2_NORM_AFFALLOFF_ACTUAL_WORDS_R2
import C30RSeatSpin.OriginalPhysicalTheActualLateMarkedCoverPaysTheExactCompactCutInTheOriginalAmbientRealization

/-! The unchanged native Majumdar–Papapetrou realization retains its same original cofinal compact cut; the horizon caps and the far end remain the ones in the original ambient construction. -/

/-! The finite MP model and its original ingress collars together
produce one actual ClassificationInput, with one asymptotically flat
end of the initial cut and an actual horizon. No native cut, ADM
functions or lifted two-form is added as an independent assertion. -/
namespace EMClassification.MPCenters
open Set Filter Function Topology TopologicalSpace ConverseGlue KNConverse
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_original_ambient_and_cut_supply_one_classification_input_and_its_literal_late_compact_cut
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (C:OriginalMPFiniteCutData P B) (i₀:Fin k) :
    let e:=B.transitions P
    let U:=fun i:Fin k=>knSignedOpenRadial (-(B.width i)) (B.width i)
    let K:=fun i:Fin k=>MPActualSignedCollar (B.width i)
    let _ : ∀i,ChartedSpace KNFourProductModel (K i):=fun i=>knActualCarrierCharts (U i)
    let _ : ∀i,ChartedSpace E (K i):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
    let S:=P.mpActualEuclideanCutOpen
    ∃(m:IsManifold STModel ∞ (Space e)),
      let _ := m
      ∃ H:ClassificationInput (M:=Space e) (S:=S),
        H.outside=range (exteriorIncl e)∧
        H.flow=P.mpActualOriginalNativeGluedStationaryFlow B∧
        H.endCount=1∧H.OriginalMarkedCofinalCore∧
        ∃J:P.actualMPExteriorOpen→E≃L[ℝ]E,
          (∀x,(J x).toContinuousLinearMap=mfderiv STModel STModel (exteriorIncl e) x)∧
          (∀x u v,H.g (exteriorIncl e x) (J x u) (J x v)=P.actualMPManifoldExteriorMetric x u v)∧
          (∀x u v,H.F (exteriorIncl e x) (J x u) (J x v)=P.actualMPManifoldExteriorFaraday x u v)∧
          (∀x,H.T (exteriorIncl e x)=J x (eAxis 0))∧
          (∀x:SpaceModel,∀_X:H.selectedEnd.R₀<‖x‖,
            ∃w:P.Exterior,w.val=WithLp.ofLp x∧
              H.selectedEnd.ι x=exteriorIncl e (P.mpActualOriginalNativeCartesianStationaryProduct (0,w))) := by
  intro e U K
  let _ : ∀i,ChartedSpace KNFourProductModel (K i):=fun i=>knActualCarrierCharts (U i)
  let _ : ∀i,ChartedSpace E (K i):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
  let S:=P.mpActualEuclideanCutOpen
  let f:=exteriorIncl e
  let h:=original_exterior_openEmbedding e
  let φ:=P.mpActualOriginalNativeGluedStationaryFlow B
  let q:=C.nativeCutGraphOnSameSpatial P B 0∘P.mpActualEuclideanCutSourceEquivalence.symm
  change ∃m:IsManifold STModel ∞ (Space e),_
  obtain ⟨g,F,V,J,Jc,T₂,SC,m,gS,FS,alt,L,Eq,Vc,Vt,DJ,Dc,Gx,Fx,Gc,Fc,O,_,_,confined,DOCeq⟩:=
    P.mp_actual_original_ingress_same_physical_ambient_electrovac_and_DOC B
  let _ : IsManifold STModel ∞ (Space e):=m
  obtain ⟨Tgen,Te⟩:=P.mp_actual_original_glued_generator_reads_native_same_physical_time B m J DJ
  let T:=fun x:Space e=>velocity (fun t=>φ.eval t x) 0
  have flowS : ContMDiff (RModel.prod STModel) STModel ∞ (fun z:ℝ×Space e=>φ.eval z.1 z.2):=
    P.mp_actual_original_native_glued_flow_is_jointly_smooth B
  obtain ⟨gStat,FStat⟩:=P.mp_actual_original_glued_tensors_are_stationary_for_same_complete_action
    B m g F J Jc DJ Dc Gx Fx Gc Fc
  obtain ⟨cut,j,Lvl,edge⟩:=C.same_actual_electrovac_admits_exact_native_original_cut
    P B 0 m g V J DJ Gx O L confined
  have xC:=P.mp_actual_original_cut_domain_connected
  let x₀:S:=xC.1.some
  obtain ⟨R,R₀,Rbounds,xy,Q,far⟩:=C.original_MP_far_graph_is_same_time_zero_for_all_real_labels P B x₀
  let a:=originalSameFarCutChart S R Q x₀
  let ι:=cut.inclusion∘a
  have rPos:0<R:=(zero_lt_one.trans_le (le_max_left _ _)).trans_le R₀
  have F₀ (x:SpaceModel) (X:R<‖x‖) :
      ι x=f (P.mpActualOriginalNativeCartesianStationaryProduct (0,⟨WithLp.ofLp x,xy x X⟩)):=by
    change (cut.inclusion∘a) x=_
    rw [j]
    exact far x X
  have A₀ (x:P.actualMPExteriorOpen):installedOpenChart («E»:=E) f h x∈atlas E (Space e):=Or.inl ⟨x,rfl⟩
  have Ff : ContMDiff STModel STModel ∞ f := fun x=>
    (original_installed_actual_smooth_inclusion_and_local_inverse («E»:=E) f h x (A₀ x)).1
  obtain ⟨_,_,_,_,_,A_smooth,_,_⟩:=original_same_far_cutChart_embedding_and_exact_local_inverse S R Q x₀
  have iS : ContMDiffOn CutModel STModel ∞ ι {x|R<‖x‖}:=cut.smooth.comp_contMDiffOn A_smooth
  obtain ⟨n,N,hk⟩:=mp_actual_marked_flat_cut_supplies_native_normal_metric_and_second_form
    P f Ff g V gS L J DJ Gx O R ι iS xy F₀
  have af:=original_mp_actual_affalloff_from_same_conformal_ends P R R₀ (endH g ι) (endK g ι n) hk
  obtain ⟨En,Enι,EnR,_⟩:=original_actual_physical_end_on_same_euclidean_cut S cut.inclusion cut.embedding
    cut.smooth g V R 1 rPos Q x₀ n N af
  have tail (r:ℝ) (rR:R≤r) :
      endTail En.ι r=endTail (P.mpActualOriginalMarkedFarCutMap B (f (q x₀))) r := by
    unfold endTail
    apply Set.image_congr
    intro x X
    have X₀ := rR.trans_lt X
    rw [Enι]
    change ι x=P.mpActualOriginalMarkedFarCutMap B (f (q x₀)) x
    exact (F₀ x X₀).trans
      (P.mp_actual_original_far_cut_map_reads_marked_physical_point B _ x (xy x X₀)).symm
  let R₁:=R+1
  have r1:R<R₁:=lt_add_of_pos_right _ zero_lt_one
  have Hdoc : DInfinity g V φ En.ι R₁=range f := by
    unfold DInfinity
    rw [tail R₁ r1.le]
    obtain ⟨A,B₀⟩:=mp_actual_original_far_marked_end_gives_cofinal_same_stationary_saturation P B (f (q x₀))
      R₁ (fun i=>(Rbounds i).trans r1.le)
    exact (DOCeq (endTail (P.mpActualOriginalMarkedFarCutMap B (f (q x₀))) R₁) R₁ A B₀).2
  have future (x:SpaceModel) (X:R₁<‖x‖):FutureTimelike g V (En.ι x) (T (En.ι x)):=
    by
      have X₀:=r1.trans X
      let y:=P.mpActualOriginalNativeCartesianStationaryProduct (0,⟨WithLp.ofLp x,xy x X₀⟩)
      have e₀:En.ι x=f y:=by rw [Enι]; exact F₀ x X₀
      rw [e₀]
      have t₀ : T (f y)=J y (eAxis 0):=Te y
      rw [t₀]
      have nT : P.actualMPManifoldExteriorMetric y (eAxis 0) (eAxis 0)<0:=
        P.actual_mp_original_punctured_native_exterior_globally_hyperbolic.2.2.2.2.2.1 y
      have L₀ : g (f y) (J y (eAxis 0)) (J y (eAxis 0))<0:=(Gx y _ _).trans_lt nT
      have O₀ : FutureCausal g V (f y) (J y (eAxis 0)):=(O y _).mpr ⟨nT.le,nT⟩
      exact ⟨L₀,O₀.2⟩
  let _ : Nonempty P.actualMPExteriorOpen := ⟨q x₀⟩
  have GH : GlobalHyperbolicityOn g V (DInfinity g V φ En.ι R₁) := by
    rw [Hdoc]
    exact original_actual_native_global_hyperbolicity_in_its_same_ambient_exterior f h A₀
      P.actualMPManifoldExteriorMetric P.actualMPManifoldExteriorObserver g V J DJ O
      P.actual_mp_original_punctured_native_exterior_globally_hyperbolic.2.2.2.2.2.2
  have Bd : Nonempty (ChartedSpace (EuclideanHalfSpace 3)
      {p:Space e//p∈closure (range cut.inclusion)}) := by
    rw [Lvl]
    exact C.actual_native_cut_closure_has_physical_halfspace_atlas P B 0
  have tailWritten (c : ℝ) (Rc : R≤c) :
      (f∘q) '' {x:S|c<‖x.val‖}=endTail En.ι c := by
    have eq : (f∘q) '' {x:S|c<‖x.val‖}=endTail ((f∘q)∘a) c := by
      ext z
      constructor
      · rintro ⟨x,X,rfl⟩
        exact ⟨x.val,X,congrArg (f∘q) (dite_eq_left (Rc.trans_lt X))⟩
      · rintro ⟨x,X,rfl⟩
        have small : R<‖x‖ := Rc.trans_lt X
        have read : a x=(⟨x,Q x small⟩:S):=dite_eq_left small
        exact ⟨⟨x,Q x small⟩,X,congrArg (f∘q) read.symm⟩
    rw [Enι,j]
    exact eq
  have sameClosure : closure (range cut.inclusion)=closure (range (f∘q)) :=
    congrArg (fun u:S→Space e=>closure (range u)) j
  obtain ⟨core,coreC,coreE⟩:=C.exact_true_closure_compact_part_and_one_same_cut_end P B 0 R
  have CE : closure (range cut.inclusion)=core∪⋃(_i:Fin 1),endTail En.ι En.R₀:=by
    rw [EnR,iUnion_const,←tailWritten R le_rfl]
    exact sameClosure.trans coreE
  have hor : (frontier (DInfinity g V φ En.ι R₁)).Nonempty:=
    Hdoc.symm ▸ C.same_native_original_exterior_has_nonempty_frontier P B i₀
  let H : ClassificationInput (M:=Space e) (S:=S):=
    {hausdorff:=T₂
     secondCountable:=SC
     g:=g
     F:=F
     g_smooth:=gS
     F_smooth:=FS
     lorentz:=L
     F_alt:=alt
     timeDirection:=V
     direction_continuous:=Vc
     timelike_direction:=Vt
     T:=T
     flow:=φ
     flow_smooth:=flowS
     complete_generator:=Tgen
     metric_stationary:=gStat
     field_stationary:=FStat
     equations:=Eq
     cut:=cut
     selectedEnd:=En
     R:=R₁
     beyond_original_radius:=EnR.symm ▸ r1
     future_tail:=future
     closure_with_boundary:=Bd
     compact_part:=core
     compact_part_compact:=coreC
     endCount:=1
     finiteEnds:=fun _=>En
     cover_closure:=CE
     end_tails_disjoint:=fun a b ab=>(ab (Subsingleton.elim a b)).elim
     globally_hyperbolic:=GH
     horizon_nonempty:=hor
     slice_edge_exterior:=Hdoc.symm ▸ edge}
  let c := R+1
  have Rc : R<c := lt_add_one _
  obtain ⟨lateCore,lateCompact,lateEq⟩:=C.exact_true_closure_compact_part_and_one_same_cut_end P B 0 c
  have lateCover : closure (range H.cut.inclusion)=
      lateCore∪⋃i,endTail (H.finiteEnds i).ι c := by
    change closure (range cut.inclusion)=lateCore∪⋃(_i:Fin 1),endTail En.ι c
    rw [iUnion_const,←tailWritten c Rc.le]
    exact sameClosure.trans lateEq
  have coreH : H.OriginalMarkedCofinalCore :=
    H.the_actual_late_open_marked_cover_produces_the_cofinal_compact_core_of_its_same_original_cut
      (fun _=>c) (fun _=>by change En.R₀<c; rwa [EnR]) lateCore lateCompact lateCover
  refine ⟨m,H,Hdoc,rfl,rfl,coreH,J,DJ,Gx,Fx,Te,?_⟩
  intro x X
  have X₀:R<‖x‖:=EnR ▸ X
  exact ⟨⟨WithLp.ofLp x,xy x X₀⟩,rfl,Enι.symm ▸ F₀ x X₀⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_ambient_and_cut_supply_one_classification_input_and_its_literal_late_compact_cut

/-! C30R §9.2, actual reverse branch. All features and charges
are read from one originally glued spacetime, one original cut
and its original distinguished end. -/
namespace EMClassification.MPCenters
open Set Function Filter Topology TopologicalSpace ConverseGlue KNConverse
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2290000
local notation "E" => SpaceTimeModel

theorem mp_actual_original_positive_distinct_centers_realize_the_published_branch_on_its_same_original_compact_cut
    (k:ℕ) (K:2≤k) (P:MPCenters k) :
    ∃A:AmbientRealization,A.hasInnerEndCount k∧A.readsMP P∧A.hasLiteralC30ROriginalCompactCut := by
  classical
  obtain ⟨B⟩:=P.mp_actual_original_finite_family_has_one_same_ingress_data
  obtain ⟨C⟩:=P.mp_actual_original_ingress_family_admits_same_disjoint_cut_data B
  let i₀:Fin k:=⟨0,lt_of_lt_of_le (by norm_num) K⟩
  let e:=B.transitions P
  let U:=fun i:Fin k=>knSignedOpenRadial (-(B.width i)) (B.width i)
  let R:=fun i:Fin k=>MPActualSignedCollar (B.width i)
  let _ : ∀i,ChartedSpace KNFourProductModel (R i):=fun i=>knActualCarrierCharts (U i)
  let _ : ∀i,ChartedSpace E (R i):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
  let M:=Space e
  let S:=P.mpActualEuclideanCutOpen
  let _ : ChartedSpace E M:=originalGluedChartedSpace e
  obtain ⟨gM,H,HD,Ht,_Ec,coreH,J,DJ,g,F,T,Mark⟩:=
    P.mp_actual_original_ambient_and_cut_supply_one_classification_input_and_its_literal_late_compact_cut B C i₀
  let _ : IsManifold STModel ∞ M:=gM
  let f:=exteriorIncl e
  have I : IsOpenEmbedding f:=original_exterior_openEmbedding e
  have FI (x:P.actualMPExteriorOpen):installedOpenChart («E»:=E) f I x∈atlas E M:=Or.inl ⟨x,rfl⟩
  let x:SpaceModel:=(1+|H.selectedEnd.R₀|) • endUnitAxis 0
  have X:H.selectedEnd.R₀<‖x‖:=by
    have Pos:0<(1+|H.selectedEnd.R₀|):=add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)
    rw [show ‖x‖=1+|H.selectedEnd.R₀| by
      unfold x
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos Pos,norm_original_end_axis_unit,mul_one]]
    exact (le_abs_self _).trans_lt (lt_add_of_pos_left _ one_pos)
  obtain ⟨w,_w,_W⟩:=Mark x X
  let x₀:=P.mpActualOriginalNativeCartesianStationaryProduct (0,w)
  have Normal:=P.mp_actual_selected_end_reads_same_rest_normalization H f J g T Mark
  obtain ⟨D,Match,D₀,D₁,D₂⟩:=
    P.mp_actual_same_original_exterior_satisfies_published_zero_angle_match H f I x₀ FI HD J DJ g F T Normal
  have Mass := P.mp_actual_same_original_selected_end_and_metric_pay_published_rest_mass
    H f I.isOpen_range HD J g T Mark D D₀ D₂
  obtain ⟨Ddual,Charges,Center⟩:=P.mp_actual_same_original_whole_flux_pays_published_far_and_each_inner_charge
    H f I HD J g F D D₀ D₁ D₂ Mark
  let A:AmbientRealization :=
    {Ambient:=M, Cut:=S, ambientTopology:=inferInstance,cutTopology:=inferInstance,
     ambientCharts:=originalGluedChartedSpace e,cutCharts:=inferInstance,ambientManifold:=gM,
     cutManifold:=inferInstance,data:=H}
  refine ⟨A,?_,?_⟩
  · have End:=P.mp_actual_original_glued_stationary_ends_keep_same_marked_outer_and_inner_poles
        B H.selectedEnd.ι H.selectedEnd.R₀ Mark
    change ∃ out:TopologicalEnd (OrbitSpace H.flow H.outside),
      IsDistinguishedOrbitEnd H.flow H.outside H.selectedEnd.ι out∧Nonempty (Fin k≃InnerEnds H.flow H.outside out)
    rw [HD,Ht]
    exact End
  · exact ⟨⟨1,D,Ddual,Match,P.mp_actual_published_every_same_original_label_has_zero_surface_gravity,Mass,Charges,Center⟩,coreH⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_positive_distinct_centers_realize_the_published_branch_on_its_same_original_compact_cut
