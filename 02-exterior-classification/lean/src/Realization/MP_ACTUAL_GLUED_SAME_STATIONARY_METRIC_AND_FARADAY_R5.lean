import TOD2_REALIZATION_ACTUAL_STATIONARY_FIELDS_FROM_GENUINE_COVER_R3
import TOD2_REALIZATION_MP_ACTUAL_NATIVE_SIGNED_STATIONARY_TWO_FIELDS
import TOD2_REALIZATION_MP_ACTUAL_EXACT_ELECTROVAC_AND_DIRECTED_DOC_ASSEMBLY_R5
import TOD2_REALIZATION_MP_ACTUAL_NATIVE_CARTESIAN_TWO_FIELDS_STATIONARY_R4

/-! The same physical glued metric and Faraday fields are
stationary under the already existing native complete action. -/
namespace EMClassification.MPCenters
open Set Function Topology TopologicalSpace ConverseGlue KNConverse
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_original_glued_tensors_are_stationary_for_same_complete_action
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) :
    let U:=fun i:Fin k=>knSignedOpenRadial (-(B.width i)) (B.width i)
    let K:=fun i:Fin k=>MPActualSignedCollar (B.width i)
    let e:=B.transitions P
    let φ:=P.mpActualOriginalNativeGluedStationaryFlow B
    let _ : ∀i:Fin k,ChartedSpace KNFourProductModel (K i):=fun i=>knActualCarrierCharts (U i)
    let _ : ∀i:Fin k,ChartedSpace E (K i):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
    IsManifold STModel ∞ (Space e)→∀(g F:MetricField (Space e)) (J:P.actualMPExteriorOpen→E≃L[ℝ]E) (Jc:∀i,K i→E≃L[ℝ]E),
      (∀x,(J x).toContinuousLinearMap=mfderiv STModel STModel (exteriorIncl e) x)→
      (∀i x,(Jc i x).toContinuousLinearMap=mfderiv STModel STModel (collarIncl e i) x)→
      (∀x u v,g (exteriorIncl e x) (J x u) (J x v)=P.actualMPManifoldExteriorMetric x u v)→
      (∀x u v,F (exteriorIncl e x) (J x u) (J x v)=P.actualMPManifoldExteriorFaraday x u v)→
      (∀i x u v,g (collarIncl e i x) (Jc i x u) (Jc i x v)=mpActualSignedProductMetric (U i) P i 1 x u v)→
      (∀i x u v,F (collarIncl e i x) (Jc i x u) (Jc i x v)=mpActualSignedProductFaraday (U i) P i 1 x u v)→
      StationaryTensor φ g∧StationaryTensor φ F := by
  intro U K e φ
  let _ : ∀i:Fin k,ChartedSpace KNFourProductModel (K i):=fun i=>knActualCarrierCharts (U i)
  let _ : ∀i:Fin k,ChartedSpace E (K i):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
  change IsManifold STModel ∞ (Space e)→∀(g F:MetricField (Space e))
    (Jx:P.actualMPExteriorOpen→E≃L[ℝ]E) (Jc:∀i,K i→E≃L[ℝ]E),_
  intro M g F Jx Jc Dx Dc Gx Fx Gc Fc
  let _ : IsManifold STModel ∞ (Space e):=M
  let _ : ∀i:Fin k,IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ (K i):=
    fun i=>kn_actual_original_carrier_smooth (U i)
  let _ : ∀i:Fin k,IsManifold STModel ∞ (K i):=
    fun _=>actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  have S : ContMDiff (RModel.prod STModel) STModel ∞ (fun z:ℝ×Space e=>φ.eval z.1 z.2):=
    P.mp_actual_original_native_glued_flow_is_jointly_smooth B
  have xt (t:ℝ) : ContMDiff STModel STModel ∞ (P.mpActualNativeCartesianTimeTranslation t):=
    P.mp_actual_original_Cartesian_time_shift_is_jointly_smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have ct (i:Fin k) (t:ℝ) : ContMDiff STModel STModel ∞ (P.mpActualOriginalNativeCollarTime B i t):=
    (kn_actual_native_open_time_translation_is_jointly_smooth (U i)).comp (contMDiff_const.prodMk contMDiff_id)
  have dx (x:P.actualMPExteriorOpen) : MDifferentiableAt STModel STModel (exteriorIncl e) x:=
    (original_installed_actual_smooth_inclusion_and_local_inverse («E»:=E) (exteriorIncl e)
      (original_exterior_openEmbedding e) x (Or.inl ⟨x,rfl⟩)).1.mdifferentiableAt (by simp)
  have dc (i:Fin k) (x:K i) : MDifferentiableAt STModel STModel (collarIncl e i) x:=
    (original_installed_actual_smooth_inclusion_and_local_inverse («E»:=E) (collarIncl e i)
      (original_collar_openEmbedding e i) x (Or.inr ⟨⟨i,x⟩,rfl⟩)).1.mdifferentiableAt (by simp)
  have make (G:MetricField (Space e)) (G₀:MetricField P.actualMPExteriorOpen) (G₁:∀i,MetricField (K i))
      (R₀:∀x u v,G (exteriorIncl e x) (Jx x u) (Jx x v)=G₀ x u v)
      (R₁:∀i x u v,G (collarIncl e i x) (Jc i x u) (Jc i x v)=G₁ i x u v)
      (P₀:∀t (x:P.actualMPExteriorOpen) (u v:E),
        G₀ (P.mpActualNativeCartesianTimeTranslation t x)
          (mfderiv STModel STModel (P.mpActualNativeCartesianTimeTranslation t) x u)
          (mfderiv STModel STModel (P.mpActualNativeCartesianTimeTranslation t) x v)=G₀ x u v)
      (P₁:∀i t (x:K i) (u v:E),
        G₁ i (P.mpActualOriginalNativeCollarTime B i t x)
          (mfderiv STModel STModel (P.mpActualOriginalNativeCollarTime B i t) x u)
          (mfderiv STModel STModel (P.mpActualOriginalNativeCollarTime B i t) x v)=G₁ i x u v) :
      StationaryTensor φ G := by
    intro t
    have W : ContMDiff STModel STModel ∞ (φ.eval t):=S.comp (contMDiff_const.prodMk contMDiff_id)
    refine ⟨W,?_⟩
    have d (x:Space e):MDifferentiableAt STModel STModel (φ.eval t) x:=
      W.contMDiffAt.mdifferentiableAt (by simp)
    have L₀ (x:P.actualMPExteriorOpen) (u v:E) :=
      original_actual_flow_intertwining_preserves_native_covariant_field
        (exteriorIncl e) dx P.mpActualNativeCartesianTimeTranslation φ.eval t
        (fun _=>(xt t).contMDiffAt.mdifferentiableAt (by simp)) d (fun _=>rfl) Jx Dx G₀ G R₀ (P₀ t) x u v
    have L₁ (i:Fin k) (x:K i) (u v:E) :=
      original_actual_flow_intertwining_preserves_native_covariant_field
        (collarIncl e i) (dc i) (P.mpActualOriginalNativeCollarTime B i) φ.eval t
        (fun _=>(ct i t).contMDiffAt.mdifferentiableAt (by simp)) d
        (P.mp_actual_original_native_glued_flow_reads_same_true_collars B i t)
        (Jc i) (Dc i) (G₁ i) G (R₁ i) (P₁ i t) x u v
    rintro (x|⟨i,⟨x,X⟩⟩) u v
    · exact (L₀ x u v).symm
    · let y:Space e:=Sum.inr ⟨i,⟨x,X⟩⟩
      have H : collarIncl e i x=y:=collarIncl_beyond e i x X
      let eq : Space e→Prop:=fun z=>G z u v=G (φ.eval t z)
        (mfderiv STModel STModel (φ.eval t) z u) (mfderiv STModel STModel (φ.eval t) z v)
      exact (congrArg eq H).mp (L₁ i x u v).symm
  exact ⟨make g P.actualMPManifoldExteriorMetric (fun i=>mpActualSignedProductMetric (U i) P i 1) Gx Gc
      (fun t x u v=>(P.mp_actual_cartesian_original_two_fields_are_stationary t x u v).1)
      (fun i t x u v=>(P.mp_actual_native_open_two_fields_preserved_by_true_time_translation i (U i) 1 t x u v).1),
    make F P.actualMPManifoldExteriorFaraday (fun i=>mpActualSignedProductFaraday (U i) P i 1) Fx Fc
      (fun t x u v=>(P.mp_actual_cartesian_original_two_fields_are_stationary t x u v).2)
      (fun i t x u v=>(P.mp_actual_native_open_two_fields_preserved_by_true_time_translation i (U i) 1 t x u v).2)⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_glued_tensors_are_stationary_for_same_complete_action
