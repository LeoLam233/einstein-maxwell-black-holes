import TOD2_REALIZATION_MP_ACTUAL_NATIVE_TIMELIKE_PIECE_AND_TWO_WAY_CHRONO_R4
import TOD2_REALIZATION_MP_ACTUAL_WHOLE_GLUED_COMPLETE_STATIONARY_FLOW_R2
import TOD2_REALIZATION_MP_ACTUAL_AMBIENT_NO_RETURN_FROM_NATIVE_ROOTS_R5
import TOD2_REALIZATION_ACTUAL_TIMELIKE_WORD_PUSH_SAME_ORIGINAL_FUTURE_R2

/-! The literal original DOC is the old MP outside, with the
same ambient time field and the same original AF swept tail. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace ConverseGlue KNConverse
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_original_ambient_Doc_from_cofinal_actual_tail_owns_exterior
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (R:ℝ) :
    let U:=fun i:Fin k=>knSignedOpenRadial (-(B.width i)) (B.width i)
    let K:=fun i:Fin k=>MPActualSignedCollar (B.width i)
    let e:=B.transitions P
    let _ : ∀i:Fin k,ChartedSpace KNFourProductModel (K i):=fun i=>knActualCarrierCharts (U i)
    let _ : ∀i:Fin k,ChartedSpace E (K i):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
    IsManifold STModel ∞ (Space e)→
    ∀(g:MetricField (Space e)) (V:(x:Space e)→TVec x) (Jx:P.actualMPExteriorOpen→E≃L[ℝ]E)
      (Jc:∀i,K i→E≃L[ℝ]E),
      (∀x,(Jx x).toContinuousLinearMap=mfderiv STModel STModel (exteriorIncl e) x)→
      (∀i x,(Jc i x).toContinuousLinearMap=mfderiv STModel STModel (collarIncl e i) x)→
      (∀x u v,g (exteriorIncl e x) (Jx x u) (Jx x v)=P.actualMPManifoldExteriorMetric x u v)→
      (∀i x u v,g (collarIncl e i x) (Jc i x u) (Jc i x v)=mpActualSignedProductMetric (U i) P i 1 x u v)→
      (∀i x,V (collarIncl e i x)=Jc i x (originalMPNativeCollarBlendedObserver (B.width i) (B.clock i) x))→
      (∀x u,FutureCausal g V (exteriorIncl e x) (Jx x u)↔
          FutureCausal P.actualMPManifoldExteriorMetric P.actualMPManifoldExteriorObserver x u)→
      ∀(A:Set (Space e)),
      A⊆range (exteriorIncl e)→
      exteriorIncl e '' {z|R<‖normMPNativeSpatialProjection z.val‖} ⊆
        saturation (P.mpActualOriginalNativeGluedStationaryFlow B) A →
      chronoPast g V (saturation (P.mpActualOriginalNativeGluedStationaryFlow B) A)=range (exteriorIncl e)∧
      DOC g V (P.mpActualOriginalNativeGluedStationaryFlow B) A=range (exteriorIncl e) := by
  intro U K e
  let _ : ∀i:Fin k,ChartedSpace KNFourProductModel (K i):=fun i=>knActualCarrierCharts (U i)
  let _ : ∀i:Fin k,ChartedSpace E (K i):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ∀i:Fin k,IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ (K i):=
    fun i=>kn_actual_original_carrier_smooth (U i)
  let _ : ∀i:Fin k,IsManifold STModel ∞ (K i):=
    fun _=>actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
  change IsManifold STModel ∞ (Space e)→_
  intro M g V Jx Jc Dx Dc Gx Gc VC VF A As H
  let _ : IsManifold STModel ∞ (Space e):=M
  let f:=exteriorIncl e
  let φ:=P.mpActualOriginalNativeGluedStationaryFlow B
  let D:=range f
  have NR := (P.mp_actual_original_ingoing_ambient_causal_cannot_return B M g V Jc Dc Gc VC).1
  have fx:=original_exterior_openEmbedding e
  have fd (x:P.actualMPExteriorOpen):MDifferentiableAt STModel STModel f x :=
    (original_installed_actual_smooth_inclusion_and_local_inverse («E»:=E) f fx x
      (by exact Or.inl ⟨x,rfl⟩)).1.mdifferentiableAt (by simp)
  have cp {x y:P.actualMPExteriorOpen}
      (C:Chronological P.actualMPManifoldExteriorMetric P.actualMPManifoldExteriorObserver x y) :
      Chronological g V (f x) (f y) :=
    original_actual_timelike_word_push_same_native_lorentz_future f fx.continuous fd
      P.actualMPManifoldExteriorMetric g P.actualMPManifoldExteriorObserver V Jx Dx Gx VF C
  have stay (t:ℝ) (p:Space e) (H:p∈D):φ.eval t p∈D := by
    obtain ⟨x,rfl⟩:=H
    exact ⟨P.mpActualNativeCartesianTimeTranslation t x,rfl⟩
  apply actual_ingoing_Doc_equals_same_exterior_from_physical_communication g V φ D A NR As stay
  rintro p ⟨x,rfl⟩
  obtain ⟨⟨y,Y,Pxy⟩,⟨z,Z,Pzx⟩⟩:=
    P.mp_actual_native_every_point_communicates_both_ways_with_each_far_tail R x
  exact ⟨⟨f y,H (mem_image_of_mem f Y),cp Pxy⟩,
    ⟨f z,H (mem_image_of_mem f Z),cp Pzx⟩⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_ambient_Doc_from_cofinal_actual_tail_owns_exterior
