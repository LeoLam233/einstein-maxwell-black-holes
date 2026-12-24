import TOD2_FORWARD_MP_ACTUAL_SAME_DUAL_GIVES_LITERAL_ORIGINAL_AND_ALL_LABEL_CHARGES_M15
import TOD2_FORWARD_MP_ACTUAL_SELECTED_ORIGINAL_CHART_SUPPLIES_OWN_SMOOTH_CLOCK_M1
import integration_tod3.RecoveryActualOriginalRestHarmonicSpheresEventuallyAdmitProtectedSweep
import integration_tod3.RecoveryActualOriginalMarkedHarmonicReceiptAndSmallShear

/-! Signed original outer and individual center charges from a single
solved raw-H ADM/Maxwell/harmonic receipt and the one spatial
registration into the normalized Euclidean development. The original
clock, positive outer orientation, and all large-radius uniform
pole-free homotopies are outputs, not external interfaces. -/
namespace EMClassification.MPCenters
open Set Function Filter Topology MeasureTheory ConverseGlue Tod3.Recovery Tod3.RestHarmonic
open scoped ContDiff Manifold Topology BigOperators NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem mp_actual_original_developing_spatial_mark_alone_determines_all_physical_charges
    (H:ClassificationInput (M:=M) (S:=S)) (t₀:ℝ) :
    ∃X:RestActualOriginalPhysicalEndReceipt H t₀,
    (∃p:ℝ≥0,p<1 ∧ LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement X.u)) ∧
    normOriginalRestHarmonicSpatialDisplacement X.u 0=0 ∧
    ∀{k:ℕ} (P:MPCenters k) (α θ:ℝ) (C:ChartDiffeo H.outside (MPregion P)),MatchesMPInAt H P α θ C→
    ∀(Y:SpaceModel→SpaceModel) (T b:ℝ),0≤b→(∀z,T≤‖z‖→‖Y z-z‖≤b)→
    ∀R:ℝ,(∀x:SpaceModel,R<‖x‖→
      actualSingleCoulombSpatialProjection (C.toFun (H.selectedEnd.ι x))=
       Y (restMassActualHarmonicSpatialForwardFromRaw X.m X.u x))→
    ∃B:MetricField M,ChargesFrom H B ((∑i,P.mass i)*Real.cos θ) ((∑i,P.mass i)*Real.sin θ)∧
      MPPhysicalCenterCharges H P θ C B := by
  obtain ⟨X,⟨p,p1,lip⟩,D0⟩:=actual_original_input_produces_one_ADM_twist_product_receipt_with_solved_small_shear H t₀
  refine ⟨X,⟨p,p1,lip⟩,D0,?_⟩
  intro k P α θ C h Y T b b0 near R reg
  obtain ⟨S₀,s0,shield⟩:=actual_recovery_all_large_original_raw_spheres_have_protected_sweep P.mpActualEuclideanCenter
    X.m X.u p p1 lip Y T b b0 near
  obtain ⟨bnd,hb⟩:=(finite_range (fun i:Fin k=>‖P.mpActualEuclideanCenter i‖)).bddAbove
  let Q:=max (max H.R R) (max bnd S₀)
  have qH:H.R≤Q:=(le_max_left H.R R).trans (le_max_left _ _)
  have qR:R≤Q:=(le_max_right H.R R).trans (le_max_left _ _)
  have qb:bnd≤Q:=(le_max_left bnd S₀).trans (le_max_right _ _)
  have qs:S₀≤Q:=(le_max_right bnd S₀).trans (le_max_right _ _)
  let W:=Y ∘ restMassActualHarmonicSpatialForwardFromRaw X.m X.u
  let τ:=fun x:SpaceModel=>(C.toFun (H.selectedEnd.ι x)) 0
  obtain ⟨endRead,smooth⟩:=P.mp_actual_original_spatial_registration_recovers_its_own_smooth_clock_and_space H C Q qH W
    (fun x hx=>reg x (qR.trans_lt hx))
  apply P.mp_actual_original_registered_end_and_every_center_have_one_physical_dual H α θ C h Q
    ((s0.trans_le qs).le) qH τ W endRead smooth
  intro r rQ
  exact ⟨fun i=>((hb (mem_range_self i)).trans qb).trans_lt rQ,shield r (qs.trans rQ.le)⟩
end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_developing_spatial_mark_alone_determines_all_physical_charges
