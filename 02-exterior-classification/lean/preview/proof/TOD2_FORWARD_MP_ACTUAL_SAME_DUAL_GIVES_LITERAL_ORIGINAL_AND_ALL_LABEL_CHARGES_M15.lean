import TOD2_FORWARD_MP_ACTUAL_PROTECTED_ORIGINAL_CUT_YIELDS_SIGNED_PHYSICAL_FLUX_M14
import TOD2_FORWARD_MP_ACTUAL_ALL_CENTER_CHARGES_FOR_THE_PRESCRIBED_PHYSICAL_DUAL_M12

/-! One physical Hodge on the entire actual D supplies both readings:
the two signed charges on the original selected end and the individual
two signed charges for every labeled puncture in that very same chart.
No electomagnetic integral, choice of dual or equality of orientation
classes is required from the caller. -/
namespace EMClassification.MPCenters
open Set Function Filter Topology MeasureTheory ConverseGlue Tod3.Recovery Tod3.ChartCovariance
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
local notation "E" => SpaceTimeModel
variable {k:ℕ}
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem mp_actual_original_registered_end_and_every_center_have_one_physical_dual
    (H:ClassificationInput (M:=M) (S:=S)) (P:MPCenters k) (α θ:ℝ)
    (C:ChartDiffeo H.outside (MPregion P)) (h:MatchesMPInAt H P α θ C)
    (R:ℝ) (R₀:0≤R) (RH:H.R≤R)
    (τ:SpaceModel→ℝ) (W:SpaceModel→SpaceModel)
    (endRead:∀x:SpaceModel,R<‖x‖→C.toFun (H.selectedEnd.ι x)=
      τ x • eAxis 0+actualSphereHomotopySpatialInclusion (W x))
    (smooth:∀x:SpaceModel,R<‖x‖→ContDiffAt ℝ ∞ τ x∧ContDiffAt ℝ ∞ W x)
    (shield:∀r:ℝ,R<r→(∀i,‖P.mpActualEuclideanCenter i‖<r) ∧
      ∃K:Set SpaceModel,IsCompact K∧K⊆(range P.mpActualEuclideanCenter)ᶜ∧
      ∀t φ (s:unitInterval),let x:=r • angularDirection t φ
        x+(s:ℝ) • (W x-x)∈K) :
    ∃B:MetricField M,ChargesFrom H B ((∑i,P.mass i)*Real.cos θ) ((∑i,P.mass i)*Real.sin θ) ∧
      MPPhysicalCenterCharges H P θ C B := by
  obtain ⟨B,dual,read⟩:=P.mp_actual_forward_one_original_Hodge_and_both_inverse_pulls H α θ C h
  refine ⟨B,⟨dual,R,RH,?_⟩,P.mp_actual_prescribed_forward_dual_gives_each_labeled_center_charge H θ C B read⟩
  intro r rR
  have r0:=lt_of_le_of_lt R₀ rR
  have norm (t φ:ℝ):‖r • angularDirection t φ‖=r:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos r0,original_actual_angular_direction_is_unit,mul_one]
  obtain ⟨far,K,ck,avoid,sweep⟩:=shield r rR
  have reg (t φ:ℝ) : (let x := r • angularDirection t φ; C.toFun (H.selectedEnd.ι x)=τ x • eAxis 0+actualSphereHomotopySpatialInclusion (W x)) :=
    endRead _ ((norm t φ).symm ▸ rR)
  have T (t φ:ℝ):ContDiffAt ℝ ∞ τ (r • angularDirection t φ):=(smooth _ ((norm t φ).symm ▸ rR)).1
  have S₀ (t φ:ℝ):ContDiffAt ℝ ∞ W (r • angularDirection t φ):=(smooth _ ((norm t φ).symm ▸ rR)).2
  exact ⟨P.mp_actual_any_registered_protected_original_cut_reads_the_model_pencil H C B (-Real.sin θ) (Real.cos θ)
    (fun z Z u v=>(read z Z u v).2) r r0 (RH.trans_lt rR) far τ W T S₀ K ck avoid sweep reg,
    P.mp_actual_any_registered_protected_original_cut_reads_the_model_pencil H C H.F (Real.cos θ) (Real.sin θ)
    (fun z Z u v=>(read z Z u v).1) r r0 (RH.trans_lt rR) far τ W T S₀ K ck avoid sweep reg⟩
end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_registered_end_and_every_center_have_one_physical_dual
