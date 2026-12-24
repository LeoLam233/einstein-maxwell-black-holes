import TOD2_REALIZATION_ACTUAL_GLOBAL_HYPERBOLICITY_FROM_ORIGINAL_OPEN_EMBEDDING_R3
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_EXTERIOR_GLOBAL_HYPERBOLICITY_R9
import TOD2_REALIZATION_KN_ACTUAL_GLUED_SAME_STATIONARY_PHYSICAL_FIELDS_R2
import TOD2_REALIZATION_KN_ACTUAL_GLUED_CARTESIAN_SAME_FIELDS_AND_TIME_R7
import TOD2_REALIZATION_KN_ACTUAL_ONE_SAME_MARKED_CUT_PAYS_AF_AND_FUTURE_T_R6_M5
import TOD2_REALIZATION_KN_ACTUAL_ORIGINAL_CUT_COMPACT_CORE_AND_SAME_TAIL_R3
import TOD2_REALIZATION_KN_ACTUAL_CUT_CLOSURE_REAL_HALFSPACE_ATLAS_R9
import TOD2_REALIZATION_ACTUAL_CARTESIAN_SMOOTH_INVERSE_CHART_FROM_SUBTYPE_R2
import TOD2_REALIZATION_KN_ACTUAL_SAME_MARKED_END_READS_TRUE_REST_MASS_R6_M4
import TOD2_REALIZATION_KN_ACTUAL_SHIFTED_CARTESIAN_DELTA_AND_DET_R2
import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_FARADAY_FROM_SAME_FIVE_SLOTS_R3
import TOD2_REALIZATION_KN_ACTUAL_ORIGINAL_MARKED_OUTER_AND_ONE_INNER_END_R4
import TOD2_REALIZATION_KN_ACTUAL_DYONIC_ELECTRIC_NORMAL_REPRESENTATIVE_R2
import TOD2_REALIZATION_KN_ACTUAL_SELECTED_SPHERES_READ_BOTH_SIGNED_CHARGES_R3_M7
import TOD2_REALIZATION_KN_ACTUAL_PUBLISHED_ELECTRIC_MATCH_ON_SAME_ORIGINAL_DOC_R3_M7
import TOD2_REALIZATION_KN_ACTUAL_PUBLISHED_GEOMETRIC_END_DEGENERACY_R3
import TOD2_NORM_AFFALLOFF_ACTUAL_WORDS_R2
import C30RSeatSpin.OriginalPhysicalTheActualLateMarkedCoverPaysTheExactCompactCutInTheOriginalAmbientRealization

/-! The unchanged native Kerr–Newman construction also retains the same original late compact cut used in the published hypothesis. -/

/-! The same one-ingress dyonic KN solution, its exact native cut,
and its true Cartesian outer end are one original ClassificationInput. -/
namespace EMClassification.KNConverse
open Set Function Filter Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3690000
local notation "E" => SpaceTimeModel

set_option backward.isDefEq.respectTransparency false in
theorem kn_actual_original_one_ingress_ambient_supplies_same_classification_input_and_its_literal_late_compact_cut
    (P:Parameters) (Qe Qm δ:ℝ) (charge:P.charge=physicalTotalKNCharge Qe Qm)
    (δ0:0<δ) (δ1:δ≤1) (near:3*P.M/4≤outer P-δ)
    (B:∀r∈Ioo (outer P-δ) (outer P+δ),-radialA P r<radialDelta P r∧radialDelta P r≤radialA P r/2) :
    let lo:=outer P-δ
    let hi:=outer P+δ
    let hl:lo<outer P:=sub_lt_self _ δ0
    let hh:outer P<hi:=lt_add_of_pos_right _ δ0
    let e:=knOriginalOnlyIngoingTransitions P lo hi hl hh
    let φ:=knActualCanonicalSingleIngressFlow P lo hi hl hh
    let X:=KNExteriorCarrier P
    let S:=knActualShiftedCartesianOpen P
    let U:=knActualShiftedFourCartesianOpen P
    let f:=exteriorIncl e
    let a:=(knActualCartesianWrite P).symm
    let c:=f∘a
    let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
    let _ : ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi):=knActualSignedProductCharts lo hi
    let _ : ∀_:Unit,ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi):=fun _=>knActualSignedProductCharts lo hi
    let _ : ChartedSpace KNFourProductModel (Space e):=originalGluedChartedSpace e
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∃ m:IsManifold STModel ∞ (Space e),
      let _:=m
      ∃ H:ClassificationInput (M:=Space e) (S:=S),
      H.outside=range f∧H.flow=φ∧H.endCount=1∧H.OriginalMarkedCofinalCore∧
      ∃J:X→E≃L[ℝ]E,∃D:U→E≃L[ℝ]E,
      (∀x,(J x).toContinuousLinearMap=mfderiv STModel STModel f x)∧
      (∀z,(D z).toContinuousLinearMap=mfderiv STModel STModel c z)∧
      (∀x u v,H.g (f x) (J x u) (J x v)=knActualNativeBLMetric P x u v)∧
      (∀x u v,H.F (f x) (J x u) (J x v)=knActualNativeBLFaraday P Qe Qm x u v)∧
      (∀z:U,H.T (c z)=D z (eAxis 0))∧
      (∀x:SpaceModel,H.selectedEnd.R₀<‖x‖→∃z:U,z.val=originalActualAffineCartesianTimeSlice 0 x∧
        H.selectedEnd.ι x=c z)∧
      ReadsRestMassAt H P.M 1 ∧
      IsOpenEmbedding c∧H.outside=range c∧
      (∀z u v,H.g (c z) (D z u) (D z v)=chartB (knActualCompactWrittenMetric P) z.val u v)∧
      (∀z u v,H.F (c z) (D z u) (D z v)=chartB (knActualCartesianWrittenFaraday P Qe Qm) z.val u v)∧
      ∃ C:ChartDiffeo (range c) (U:Set E),
        (∀z:U,C.toFun (c z)=z.val∧C.invFun z.val=c z)∧
        ∀z:U,∀u:E,(mfderiv STModel STModel C.invFun z.val u:E)=D z u := by
  intro lo hi hl hh e φ X S U f a c
  let K:=KNSignedCollarCarrier lo hi
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
  let _ : ∀_:Unit,ChartedSpace KNFourProductModel K:=fun _=>knActualSignedProductCharts lo hi
  let _ : ChartedSpace KNFourProductModel (Space e):=originalGluedChartedSpace e
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold STModel ∞ X:=kn_actual_original_exterior_has_published_four_axis_manifold P
  have I:IsOpenEmbedding f:=original_exterior_openEmbedding e
  obtain ⟨g,F,V,T,J,Jc,T₂,SC,m,gS,FS,alt,L,Eq,Vc,Vt,Ps,Tg,DJ,Jcd,Gx,Fx,Gc,Fc,Ox,Conf,DOCeq⟩:=
    kn_actual_canonical_same_electrovac_future_flow_and_DOC P Qe Qm δ charge δ0 δ1 near B
  let _ : IsManifold STModel ∞ (Space e):=m
  have A (x:X):installedOpenChart («E»:=E) f I x∈atlas E (Space e):=
    original_installed_open_chart_keeps_exact_linear_receiving_member knProductToPublishedModel f I x (Or.inl ⟨x,rfl⟩)
  have fS:ContMDiff STModel STModel ∞ f:=fun x=>
    (original_installed_actual_smooth_inclusion_and_local_inverse («E»:=E) f I x (A x)).1
  have Ht (t:ℝ) (x:X):φ.eval t (f x)=f (knOriginalExteriorTimeShift P t x):=
    kn_actual_ingoing_glued_stationary_reads_exterior P lo hi hl hh t x
  obtain ⟨D,cS,cI,cR,dD,Q,Obs,FT,Te⟩:=
    kn_actual_lifted_Cartesian_open_chart_has_same_metric_clock_and_generator P g V T φ Vt Tg f fS I J DJ Gx Ox Ht
  obtain ⟨gStat,FStat⟩:=
    kn_actual_original_ingress_two_fields_are_stationary P lo hi Qe Qm hl hh m g F J Jc DJ Jcd Gx Fx Gc Fc
  let ρ:=δ
  let τ:ℝ:=0
  let q:=knActualOriginalCutGraph P ρ τ δ0
  obtain ⟨cut,j,level,edge⟩:=kn_actual_same_electrovac_admits_original_spacelike_native_cut
    P lo hi ρ τ hl hh δ0 m g V J DJ Gx Ox L Conf
  have Hhi:hi≤outer P+ρ:=le_rfl
  let s₀:S:=(kn_actual_native_cartesian_cut_source_is_connected P).1.some
  have jC (x:S):cut.inclusion x=c (knActualCartesianWrite P (q x)):=by
    rw [j]
    exact congrArg f ((knActualCartesianWrite P).symm_apply_apply (q x)).symm
  obtain ⟨R,Rpos,QR,En,EnR,Enι,EnMark,EnT⟩:=
    kn_actual_original_KN_cut_owns_one_AFFalloff_and_future_T_end P ρ τ 0 δ0 g gS L V T
      cut.inclusion cut.embedding cut.smooth s₀ c cS D jC dD Q Obs FT Te
  let r:=R+1
  have r₀:R<r:=lt_add_of_pos_right _ zero_lt_one
  have cv (s:ℝ) (S₀:R≤s) : endTail En.ι s=(f∘q) '' {x:S|s<‖x.val‖} := by
    unfold endTail
    rw [Enι,j]
    ext z
    constructor
    · rintro ⟨x,X,rfl⟩
      have X₀:R<‖x‖:=S₀.trans_lt X
      exact ⟨⟨x,QR x X₀⟩,X,congrArg (f∘q) (by simp only [originalSameFarCutChart,dite_eq_left X₀])⟩
    · rintro ⟨x,X,rfl⟩
      have X₀:R<‖x.val‖:=S₀.trans_lt X
      exact ⟨x.val,X,congrArg (f∘q) (by simp only [originalSameFarCutChart,dite_eq_left X₀])⟩
  have Hdoc:DInfinity g V φ En.ι r=range f:=by
    unfold DInfinity
    rw [cv r r₀.le]
    obtain ⟨A₀,A₁⟩:=kn_actual_original_cut_marking_gives_cofinal_stationary_saturation P lo hi ρ τ r hl hh δ0
    exact (DOCeq (r+P.M) _ A₀ A₁).2
  let _ : Nonempty X:=⟨q s₀⟩
  have GH : GlobalHyperbolicityOn g V (DInfinity g V φ En.ι r):=by
    rw [Hdoc]
    exact original_actual_native_global_hyperbolicity_in_its_same_ambient_exterior f I A
      (knActualNativeBLMetric P) (knActualNativeBLObserver P) g V J DJ Ox
      (kn_actual_original_native_BL_exterior_is_globally_hyperbolic P).2.2.2.2
  have Bd:Nonempty (ChartedSpace (EuclideanHalfSpace 3) {p:Space e//p∈closure (range cut.inclusion)}):=by
    rw [level]
    exact kn_actual_original_cut_closure_has_same_ambient_halfspace_atlas P lo hi ρ τ hl hh δ0 Hhi
  obtain ⟨⟨core,coreC,coreEq⟩,hor⟩:=kn_actual_original_cut_closed_core_and_same_shifted_cartesian_tail
    P lo hi ρ τ R hl hh δ0 Hhi
  have CE:closure (range cut.inclusion)=core∪⋃(_i:Fin 1),endTail En.ι En.R₀:=by
    rw [EnR,iUnion_const,cv R le_rfl]
    exact (congrArg (fun k:S→Space e => closure (range k)) j).trans coreEq
  let H:ClassificationInput (M:=Space e) (S:=S):=
    {hausdorff:=T₂,secondCountable:=SC,g:=g,F:=F,g_smooth:=gS,F_smooth:=FS,lorentz:=L,F_alt:=alt,
     timeDirection:=V,direction_continuous:=Vc,timelike_direction:=Vt,T:=T,flow:=φ,flow_smooth:=Ps,
     complete_generator:=Tg,metric_stationary:=gStat,field_stationary:=FStat,equations:=Eq,cut:=cut,selectedEnd:=En,
     R:=r,beyond_original_radius:=EnR.symm ▸ r₀,
     future_tail:=fun x X=>EnT x (r₀.trans X),closure_with_boundary:=Bd,compact_part:=core,
     compact_part_compact:=coreC,endCount:=1,finiteEnds:=fun _=>En,cover_closure:=CE,
     end_tails_disjoint:=fun a b ab=>(ab (Subsingleton.elim a b)).elim,
     globally_hyperbolic:=GH,horizon_nonempty:=Hdoc.symm ▸ hor,slice_edge_exterior:=Hdoc.symm ▸ edge}
  obtain ⟨⟨lateCore,lateCompact,lateEq⟩,_⟩:=
    kn_actual_original_cut_closed_core_and_same_shifted_cartesian_tail P lo hi ρ τ r hl hh δ0 Hhi
  have lateCover : closure (range H.cut.inclusion)=
      lateCore∪⋃i,endTail (H.finiteEnds i).ι r := by
    change closure (range cut.inclusion)=lateCore∪⋃(_i:Fin 1),endTail En.ι r
    rw [iUnion_const,cv r r₀.le]
    exact (congrArg (fun k:S→Space e=>closure (range k)) j).trans lateEq
  have coreH : H.OriginalMarkedCofinalCore :=
    H.the_actual_late_open_marked_cover_produces_the_cofinal_compact_core_of_its_same_original_cut
      (fun _=>r) (fun _=>by change En.R₀<r; rwa [EnR]) lateCore lateCompact lateCover
  have Mark (x:SpaceModel) (X:R<‖x‖):∃z:U,z.val=originalActualAffineCartesianTimeSlice 0 x∧En.ι x=c z:=
    ⟨knActualCartesianWrite P (q ⟨x,QR x X⟩),
      kn_actual_original_cut_far_real_cartesian_marking P ρ τ δ0 ⟨x,QR x X⟩
        (by have B₀:outer P+2*ρ-P.M≤R:=((le_max_right _ _).trans (le_max_right _ _)).trans Rpos
            change outer P+2*ρ≤‖x‖+P.M
            linarith only [B₀,X]),
      EnMark x X⟩
  let b:=Function.invFun f
  obtain ⟨bL,_,_,bS,_⟩:=original_actual_installed_inverse_on_full_exact_range f I A
  let p:Space e→U:=(knActualCartesianWrite P)∘b
  have pL (z:U):p (c z)=z:=by
    change knActualCartesianWrite P (b (f (a z)))=z
    exact (congrArg (knActualCartesianWrite P) (bL (a z))).trans
      ((knActualCartesianWrite P).apply_symm_apply z)
  have pS:ContMDiffOn STModel STModel ∞ p (range c):=by
    rw [cR]
    exact (kn_actual_entire_Cartesian_write_and_inverse_are_smooth P).1.comp_contMDiffOn bS
  obtain ⟨C,C₀,C₁⟩:=original_actual_open_Euclidean_smooth_embedding_with_actual_inverse_chartDiffeo
    U c p cS pS pL (knActualCartesianWrite P (q s₀)) D dD
  have mass:ReadsRestMassAt H P.M 1:=
    kn_actual_same_marked_original_end_pays_published_unit_rest_mass P H c cI (Hdoc.trans cR.symm)
      D Te Q ρ τ R δ0.le Mark C C₀ C₁
  have DC (z:U) (u:E):D z u=J (a z) (mfderiv STModel STModel a z u):=by
    have Pa:MDifferentiableAt STModel STModel a z:=
      (kn_actual_entire_Cartesian_write_and_inverse_are_smooth P).2.contMDiffAt.mdifferentiableAt (by simp)
    have Fd:MDifferentiableAt STModel STModel f (a z):=fS.contMDiffAt.mdifferentiableAt (by simp)
    have V₀ := mfderiv_comp_apply z Fd Pa u
    exact (congrArg (fun R:E→L[ℝ]E=>R u) (dD z)).trans (V₀.trans
      (congrArg (fun R:E→L[ℝ]E=>R (mfderiv STModel STModel a z u)) (DJ (a z))).symm)
  have Fread (z:U) (u v:E):F (c z) (D z u) (D z v)=
      chartB (knActualCartesianWrittenFaraday P Qe Qm) z.val u v:=by
    change F (f (a z)) (D z u) (D z v)=_
    rw [DC z u,DC z v,Fx]
    exact kn_actual_same_Cartesian_inverse_pulls_actual_Faraday_bilinear P Qe Qm z u v
  refine ⟨m,H,Hdoc,rfl,rfl,coreH,J,D,DJ,dD,Gx,Fx,Te,?_,mass,cI,Hdoc.trans cR.symm,
    (fun z=>Q z (kn_actual_compact_radial_delta_positive_in_entire_Cartesian_exterior P z).ne'),Fread,C,C₀,C₁⟩
  intro x X
  exact Mark x (EnR ▸ X)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_original_one_ingress_ambient_supplies_same_classification_input_and_its_literal_late_compact_cut

/-! C30R §9.1: the genuinely constructed one-ingress spacetime
realizes the exact published KN branch for every allowed dyonic
parameter set, including zero charge, zero spin and the equality case. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace ConverseGlue KNParameters
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
local notation "E" => SpaceTimeModel

set_option backward.isDefEq.respectTransparency false in
theorem kn_actual_admissible_dyonic_parameters_realize_published_one_inner_end_on_the_same_original_compact_cut
    (p:KNParameters) : ∃A:AmbientRealization,A.hasInnerEndCount 1∧A.readsKN p∧A.hasLiteralC30ROriginalCompactCut := by
  let pe:=p.originalActualElectricRepresentative
  let P:=pe.toPhysicalConverse
  have C:P.charge=physicalTotalKNCharge p.electric p.magnetic:=
    p.original_actual_electric_representative_keeps_physical_radial_charge_parameter
  obtain ⟨θ,qe,qm⟩:=p.original_actual_electric_representative_one_same_signed_rotation
  obtain ⟨δ,δ₀,δ₁,near,B⟩:=kn_actual_one_uniform_outer_ingress_comes_from_actual_root P
  let lo:=outer P-δ
  let hi:=outer P+δ
  have hl:lo<outer P:=sub_lt_self _ δ₀
  have hh:outer P<hi:=lt_add_of_pos_right _ δ₀
  let e:=knOriginalOnlyIngoingTransitions P lo hi hl hh
  let φ:=knActualCanonicalSingleIngressFlow P lo hi hl hh
  let X:=KNExteriorCarrier P
  let K:=KNSignedCollarCarrier lo hi
  let S:=knActualShiftedCartesianOpen P
  let U:=knActualShiftedFourCartesianOpen P
  let f:=exteriorIncl e
  let a:=(knActualCartesianWrite P).symm
  let c:=f∘a
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
  let _ : ∀_:Unit,ChartedSpace KNFourProductModel K:=fun _=>knActualSignedProductCharts lo hi
  let _ : ChartedSpace KNFourProductModel (Space e):=originalGluedChartedSpace e
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace knProductToPublishedModel
  obtain ⟨m,H,Hout,Hflow,_,coreH,J,D,_,_,_,_,T,Mark,Mass,embedding,O,G,F,CH,CH₀,CH₁⟩:=
    kn_actual_original_one_ingress_ambient_supplies_same_classification_input_and_its_literal_late_compact_cut
      P p.electric p.magnetic δ C δ₀ δ₁ near B
  let _ : IsManifold STModel ∞ (Space e):=m
  let Z:SpaceModel:=(1+|H.selectedEnd.R₀|) • endUnitAxis 0
  have Z₀ : H.selectedEnd.R₀<‖Z‖:=by
    have D : 0<1+|H.selectedEnd.R₀|:=add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)
    change H.selectedEnd.R₀<‖(1+|H.selectedEnd.R₀|) • endUnitAxis 0‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos D,norm_original_end_axis_unit,mul_one]
    exact (le_abs_self _).trans_lt (lt_add_of_pos_left _ one_pos)
  obtain ⟨z₀,_,_⟩:=Mark Z Z₀
  have Charge:=kn_actual_same_original_selected_end_carries_the_physical_charge_pair
    P p.electric p.magnetic H.selectedEnd.R₀ H c embedding O CH D CH₀ CH₁ G F Mark
  have Eq:=kn_actual_same_original_DOC_matches_published_electric_model_at_one_angle
    pe p.electric p.magnetic θ rfl qe qm H Mass.1 c embedding O CH z₀ D CH₀ CH₁ T G F
  have Ends := kn_actual_original_marked_cartesian_tail_selects_exactly_one_inner_end
    P lo hi 0 H.selectedEnd.R₀ hl hh H.selectedEnd.ι Mark
  let A:AmbientRealization:=
    {Ambient:=Space e,Cut:=S,ambientTopology:=inferInstance,cutTopology:=inferInstance,
     ambientCharts:=inferInstance,cutCharts:=inferInstance,ambientManifold:=m,
     cutManifold:=inferInstance,data:=H}
  refine ⟨A,?_,?_⟩
  · change ∃out:TopologicalEnd (OrbitSpace H.flow H.outside),
      IsDistinguishedOrbitEnd H.flow H.outside H.selectedEnd.ι out∧Nonempty (Fin 1≃InnerEnds H.flow H.outside out)
    rw [Hout,Hflow]
    exact Ends
  · exact ⟨⟨pe,rfl,rfl,rfl,rfl,1,θ,Eq,kn_actual_same_root_pays_published_end_degeneracy pe,
      Mass,Charge,qe,qm⟩,coreH⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_admissible_dyonic_parameters_realize_published_one_inner_end_on_the_same_original_compact_cut
