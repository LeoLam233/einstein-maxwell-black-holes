import TOD2_FORWARD_MP_ACTUAL_ORIGINAL_END_CUT_READS_ANY_SMOOTH_ANGULAR_MAP_M11
import TOD2_NORM_ACTUAL_ORIGINAL_TAIL_ORIENTATION_COCYCLE

/-! The original chart itself supplies the angular clock and the
smoothness of the developed spatial labels.  Only the actual
spatial registration is passed by the Euclidean-development proof:
a separate spacetime time-marking or a smooth harmonic correction on
the entire exterior is neither needed nor assumed. -/
namespace EMClassification.MPCenters
open Set Function Filter Topology ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
local notation "E" => SpaceTimeModel
variable {k:ℕ}
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem mp_actual_original_spatial_registration_recovers_its_own_smooth_clock_and_space
    (H:ClassificationInput (M:=M) (S:=S)) (P:MPCenters k) (C:ChartDiffeo H.outside (MPregion P))
    (R:ℝ) (rH:H.R≤R) (W:SpaceModel→SpaceModel)
    (registered:∀x:SpaceModel,R<‖x‖→actualSingleCoulombSpatialProjection (C.toFun (H.selectedEnd.ι x))=W x) :
    let τ:=fun x:SpaceModel=>(C.toFun (H.selectedEnd.ι x)) 0
    (∀x:SpaceModel,R<‖x‖→C.toFun (H.selectedEnd.ι x)=τ x • eAxis 0+actualSphereHomotopySpatialInclusion (W x))∧
    (∀x:SpaceModel,R<‖x‖→ContDiffAt ℝ ∞ τ x∧ContDiffAt ℝ ∞ W x) := by
  intro τ
  let f:=C.toFun∘H.selectedEnd.ι
  have split (z:E):z=z 0 • eAxis 0+actualSphereHomotopySpatialInclusion (actualSingleCoulombSpatialProjection z):=by
    ext i
    fin_cases i
    · change z 0=z 0*(1:ℝ)+0; ring
    · change z 1=z 0*(0:ℝ)+z 1; ring
    · change z 2=z 0*(0:ℝ)+z 2; ring
    · change z 3=z 0*(0:ℝ)+z 3; ring
  let O:Set SpaceModel:={x|R<‖x‖}
  have openR:IsOpen O:=isOpen_lt continuous_const continuous_norm
  have open0:IsOpen {x:SpaceModel|H.selectedEnd.R₀<‖x‖}:=isOpen_lt continuous_const continuous_norm
  have out (x:SpaceModel) (X:x∈O):H.selectedEnd.ι x∈H.outside:=by
    let q:H.FarLabel:=⟨x,rH.trans_lt X⟩
    change H.selectedEnd.ι q.val∈H.outside
    rw [←H.actualTailCut_val q]
    exact (H.actualTailCut q).val.property
  have smooth (x:SpaceModel) (X:x∈O):ContDiffAt ℝ ∞ f x:=by
    have hι:=H.selectedEnd.smooth.contMDiffAt (open0.mem_nhds (H.beyond_original_radius.trans (rH.trans_lt X)))
    have hc:=C.smooth.contMDiffAt (H.actualOutside_isOpen.mem_nhds (out x X))
    exact contMDiffAt_iff_contDiffAt.mp (hc.comp x hι)
  constructor
  · intro x X
    exact (split (f x)).trans (congrArg (fun v:SpaceModel=>τ x • eAxis 0+actualSphereHomotopySpatialInclusion v) (registered x X))
  · intro x X
    have W₀:W=ᶠ[𝓝 x]actualSingleCoulombSpatialProjection∘f:=(openR.eventually_mem X).mono fun z hz=>(registered z hz).symm
    exact ⟨(axisRead 0).contDiff.contDiffAt.comp x (smooth x X),
      (actualSingleCoulombSpatialProjection.contDiff.contDiffAt.comp x (smooth x X)).congr_of_eventuallyEq W₀⟩
end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_spatial_registration_recovers_its_own_smooth_clock_and_space
