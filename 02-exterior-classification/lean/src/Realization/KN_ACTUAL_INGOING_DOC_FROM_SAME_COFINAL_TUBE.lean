import TOD2_REALIZATION_KN_ACTUAL_BL_NATIVE_TWO_WAY_FAR_COMMUNICATION_R4
import TOD2_REALIZATION_KN_ACTUAL_ONLY_INGOING_GLUED_COMPLETE_SMOOTH_TIME_R2
import TOD2_REALIZATION_ACTUAL_TIMELIKE_WORD_PUSH_SAME_ORIGINAL_FUTURE_R2
import TOD2_REALIZATION_ACTUAL_GLUE_PUBLISHED_INCLUSIONS_TRUE_DIFFERENTIAL

/-! Recognition of the literal original KN DOC in the same
single-ingress ambient. The outer tube is the true BL tail and
only cofinal inclusion in the marked saturation is required. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
local notation "E" => SpaceTimeModel

theorem kn_actual_original_same_ambient_DOC_from_original_cofinal_communication
    (P:Parameters) (lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi) (R:ℝ) :
    let X:=KNExteriorCarrier P
    let K:=KNSignedCollarCarrier lo hi
    let e:=knOriginalOnlyIngoingTransitions P lo hi hl hh
    let D:=range (exteriorIncl e)
    let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
    let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
    let _ : ∀_:Unit,ChartedSpace KNFourProductModel K:=fun _=>knActualSignedProductCharts lo hi
    let _ : ChartedSpace KNFourProductModel (Space e):=originalGluedChartedSpace e
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀(g:MetricField (Space e)) (V:(x:Space e)→TVec x) (J:X→E≃L[ℝ]E)
      (φ:StationaryFlow (Space e)),
      (∀t x,φ.eval t x=knOriginalOnlyIngoingStationaryShift P lo hi hl hh t x)→
      (∀x,(J x).toContinuousLinearMap=mfderiv STModel STModel (exteriorIncl e) x)→
      (∀x u v,g (exteriorIncl e x) (J x u) (J x v)=knActualNativeBLMetric P x u v)→
      (∀x u,FutureCausal g V (exteriorIncl e x) (J x u)↔
        FutureCausal (knActualNativeBLMetric P) (knActualNativeBLObserver P) x u)→
      (∀x y,CausalPiece g V x y→y∈D→x∈D)→
      ∀(A:Set (Space e)),A⊆D→
        exteriorIncl e '' {y:X|R<y.2.1.val}⊆saturation φ A →
        chronoPast g V (saturation φ A)=D∧DOC g V φ A=D := by
  intro X K e D
  let I:=modelWithCornersSelf ℝ KNFourProductModel
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
  let _ : ∀_:Unit,ChartedSpace KNFourProductModel K:=fun _=>knActualSignedProductCharts lo hi
  let _ : ChartedSpace KNFourProductModel (Space e):=originalGluedChartedSpace e
  let _ : IsManifold I ∞ X:=kn_actual_exterior_carrier_manifold P
  let _ : ∀_:Unit,IsManifold I ∞ K:=fun _=>kn_actual_signed_carrier_manifold lo hi
  let _ : IsManifold I ∞ (Space e):=kn_actual_original_only_ingoing_physical_glue_smooth P lo hi hl hh
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E (Space e):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold STModel ∞ X:=actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  let _ : IsManifold STModel ∞ (Space e):=actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  change ∀(g:MetricField (Space e)) (V:(x:Space e)→TVec x) (J:X→E≃L[ℝ]E)
      (φ:StationaryFlow (Space e)),_
  intro g V J φ ev DJ GX VX NR A AS H
  let f:=exteriorIncl e
  let h:=original_exterior_openEmbedding e
  have fd (x:X):MDifferentiableAt STModel STModel f x :=
    (original_installed_actual_smooth_inclusion_and_local_inverse («E»:=E) f h x
      (original_installed_open_chart_keeps_exact_linear_receiving_member knProductToPublishedModel _ h x
        (Or.inl ⟨x,rfl⟩))).1.mdifferentiableAt (by simp)
  have cp {x y:X} (C:Chronological (knActualNativeBLMetric P) (knActualNativeBLObserver P) x y) :
      Chronological g V (f x) (f y) :=
    original_actual_timelike_word_push_same_native_lorentz_future f h.continuous fd
      (knActualNativeBLMetric P) g (knActualNativeBLObserver P) V J DJ GX VX C
  have stay (t:ℝ) (x:Space e) (X:x∈D):φ.eval t x∈D := by
    obtain ⟨y,rfl⟩:=X
    exact ⟨knOriginalExteriorTimeShift P t y,(ev t (f y)).trans
      (kn_actual_ingoing_glued_stationary_reads_exterior P lo hi hl hh t y) |>.symm⟩
  apply actual_ingoing_Doc_equals_same_exterior_from_physical_communication g V φ D A NR AS stay
  rintro p ⟨x,rfl⟩
  obtain ⟨⟨y,Y,Pxy⟩,⟨z,Z,Pzx⟩⟩:=kn_actual_original_BL_every_point_communicates_both_ways_with_each_far_tail P R x
  exact ⟨⟨f y,H (mem_image_of_mem f Y),cp Pxy⟩,⟨f z,H (mem_image_of_mem f Z),cp Pzx⟩⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_original_same_ambient_DOC_from_original_cofinal_communication
