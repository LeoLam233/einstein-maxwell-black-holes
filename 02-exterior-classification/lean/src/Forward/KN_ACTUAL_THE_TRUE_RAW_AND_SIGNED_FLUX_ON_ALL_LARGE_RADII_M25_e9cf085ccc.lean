import TOD2_FORWARD_KN_ACTUAL_ONE_SIGNED_CARTESIAN_FRAME_CONNECTS_THE_GENUINE_ORTHOGONAL_SPHERE_WITHOUT_HORIZON_CROSSING_M25
import TOD2_FORWARD_KN_ACTUAL_ANY_TWO_FAR_ANGULAR_CHARTS_ON_THE_SAME_COMPACT_KN_SHELL_HAVE_EQUAL_TRUE_FLUX_M24

/-! A compact annulus with explicit inner radius δr contains all the
actual chords joining two marked round spheres. Combining the two
homotopies yields an equality of signed integrals, not just a limiting
monopole. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Metric ConverseGlue MPCenters
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation "E" => SpaceTimeModel
local notation "π₃" => actualSingleCoulombSpatialProjection

theorem kn_actual_two_native_orthogonal_frames_with_nonopposition_have_a_physical_compact_shell_at_every_large_radius
    (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (D:SpaceModel→L[ℝ]SpaceModel) (dn:∀x,‖D x‖=‖x‖)
    (κ:ℝ) (kp:0<κ) (ch:∀x:SpaceModel,∀s∈Icc (0:ℝ) 1,κ*‖x‖≤‖(1-s) • D x+s • A x‖)
    (m r:ℝ) (r0:0<r) (far:m/κ<r):
    ∃K:Set SpaceModel,IsCompact K ∧ K⊆{z|m<‖z‖} ∧ ∀t φ (s:unitInterval),let x:=r • angularDirection t φ
      D x+(s:ℝ) • (A x-D x)∈K := by
  let K:=closedBall (0:SpaceModel) r ∩ {y:SpaceModel|κ*r≤‖y‖}
  have exc:m<κ*r:=by simpa only [mul_comm] using (div_lt_iff₀ kp).mp far
  refine ⟨K,(isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm),fun y hy=>exc.trans_le hy.2,?_⟩
  intro t φ s
  let x:=r • angularDirection t φ
  have rx:‖x‖=r:=by rw [show x=r • angularDirection t φ from rfl,norm_smul,Real.norm_of_nonneg r0.le,original_actual_angular_direction_is_unit,mul_one]
  have mv:D x+(s:ℝ) • (A x-D x)=(1-(s:ℝ)) • D x+(s:ℝ) • A x:=by
    rw [sub_smul,one_smul,smul_sub]
    abel
  have upper:‖(1-(s:ℝ)) • D x+(s:ℝ) • A x‖≤r:=calc
    _≤‖(1-(s:ℝ)) • D x‖+‖(s:ℝ) • A x‖:=norm_add_le _ _
    _=r:=by rw [norm_smul,norm_smul,dn,A.norm_map,rx,Real.norm_of_nonneg (sub_nonneg.mpr s.property.2),
      Real.norm_of_nonneg s.property.1];ring
  change D x+(s:ℝ) • (A x-D x)∈K
  rw [mv]
  exact ⟨mem_closedBall.mpr (by rw [dist_zero_right];exact upper),rx ▸ ch x s s.property⟩

theorem kn_actual_one_compact_orthogonal_then_original_clock_sweep_gives_exact_normalized_flux
    (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (D:SpaceModel→L[ℝ]SpaceModel) (dn:∀x,‖D x‖=‖x‖)
    (κ:ℝ) (kp:0<κ) (ch:∀x:SpaceModel,∀s∈Icc (0:ℝ) 1,κ*‖x‖≤‖(1-s) • D x+s • A x‖)
    (m r:ℝ) (r0:0<r) (far:m/κ<r) (T:SpaceModel→ℝ) (W:SpaceModel→SpaceModel)
    (t:∀a b,ContDiffAt ℝ ∞ T (r • angularDirection a b)) (w:∀a b,ContDiffAt ℝ ∞ W (r • angularDirection a b))
    (sweep:∃K:Set SpaceModel,IsCompact K ∧ K⊆{z|m<‖z‖} ∧ ∀a b (s:unitInterval),let x:=r • angularDirection a b
      A x+(s:ℝ) • (W x-A x)∈K)
    (B:Cov2) (Bs:∀i j,ContDiffOn ℝ ∞ (fun z=>B z i j) (π₃ ⁻¹' {x|m<‖x‖}))
    (alt:∀z,π₃ z∈{x|m<‖x‖}→(B z).transpose= -B z)
    (closed:∀z,π₃ z∈{x|m<‖x‖}→∀i j k,exteriorDerivative B z i j k=0):
    knActualEndReadFlux r T W B=knActualEndReadFlux r (fun _=>0) D B := by
  obtain ⟨K,ck,sub,sw⟩:=sweep
  obtain ⟨J,cj,sj,sc⟩:=kn_actual_two_native_orthogonal_frames_with_nonopposition_have_a_physical_compact_shell_at_every_large_radius A D dn κ kp ch m r r0 far
  let Ω:Set SpaceModel:={x|m<‖x‖}
  have o:IsOpen Ω:=isOpen_lt continuous_const continuous_norm
  have ds (a b:ℝ):ContDiffAt ℝ ∞ D (r • angularDirection a b):=D.contDiff.contDiffAt
  have as₀ (a b:ℝ):ContDiffAt ℝ ∞ A (r • angularDirection a b):=A.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt
  have ta (a b:ℝ):ContDiffAt ℝ ∞ (fun _:SpaceModel=>(0:ℝ)) (r • angularDirection a b):=contDiffAt_const
  exact (kn_actual_original_compact_clock_and_space_interpolation_preserves_normalized_end_flux Ω K o ck sub r _ T A W
    ta t as₀ w sw B Bs alt closed).trans (kn_actual_original_compact_clock_and_space_interpolation_preserves_normalized_end_flux Ω J o cj sj r _ _ D A
      ta ta ds as₀ sc B Bs alt closed)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_two_native_orthogonal_frames_with_nonopposition_have_a_physical_compact_shell_at_every_large_radius
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_compact_orthogonal_then_original_clock_sweep_gives_exact_normalized_flux
