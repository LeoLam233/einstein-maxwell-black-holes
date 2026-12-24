
import TOD2_REALIZATION_KN_ACTUAL_SHIFTED_CARTESIAN_DELTA_AND_DET_R2
import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_FARADAY_FROM_SAME_FIVE_SLOTS_R3
import TOD2_REALIZATION_KN_ACTUAL_BL_NATIVE_FARADAY_SMOOTH
import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_REGULAR_METRIC_OUTER_CONNECTION_R5

/-! Same Cartesian coefficients are smooth at all actual exterior
points and antipodal poles. No polar chart is used in this assertion. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
local notation "E" => SpaceTimeModel

theorem kn_actual_cartesian_original_g_and_F_coefficients_smooth_every_axis
    (P:Parameters) (Qe Qm:ℝ) (i j:Ix4) :
    let U:=knActualShiftedFourCartesianOpen P
    ContDiffOn ℝ ∞ (fun z=>knActualCompactWrittenMetric P z i j) (U:Set E) ∧
    ContDiffOn ℝ ∞ (fun z=>knActualCartesianWrittenFaraday P Qe Qm z i j) (U:Set E) := by
  intro U
  have whole (z:U) : ContDiffAt ℝ ∞ (fun y:E=>knActualCompactWrittenMetric P y i j) z.val∧
      ContDiffAt ℝ ∞ (fun y:E=>knActualCartesianWrittenFaraday P Qe Qm y i j) z.val:=by
    let p:=knActualCartesianSpatialCL
    let R:=fun y:E=>‖p y‖
    let q:=fun y:E=>(R y)⁻¹
    let n:=fun y:E=>WithLp.ofLp (originalActualEuclideanDirection (p y))
    let r:=fun y:E=>R y+P.M
    have R₀:0<R z.val:=((sub_nonneg.mpr (kn_original_root_exact_and_nonnegative P (outer P)).2.2).trans_lt z.property)
    have Z:p z.val≠0:=norm_pos_iff.mp R₀
    have R₁:ContDiffAt ℝ ∞ R z.val:=(contDiffAt_norm ℝ Z).comp z.val p.contDiff.contDiffAt
    have Q₀:ContDiffAt ℝ ∞ q z.val:=R₁.inv R₀.ne'
    have Ns : ContDiffAt ℝ ∞ (fun y:E=>originalActualEuclideanDirection (p y)) z.val:=
      (actual_euclidean_unit_direction_smooth_on_punctured_space.contDiffAt
        (isClosed_singleton.isOpen_compl.mem_nhds Z)).comp z.val p.contDiff.contDiffAt
    have N (a:Ix3):ContDiffAt ℝ ∞ (fun y:E=>n y a) z.val:=by
      let l:SpaceModel→L[ℝ]ℝ := EuclideanSpace.proj a
      exact (l.contDiff.contDiffAt.comp z.val Ns : ContDiffAt ℝ ∞ (l∘fun y:E=>originalActualEuclideanDirection (p y)) z.val)
    have Rs:ContDiffAt ℝ ∞ r z.val:=R₁.add contDiffAt_const
    constructor
    · let H:=fun y:E=>(q y,originalActualEuclideanDirection (p y))
      have S : H z.val∈knActualFarProfileRoom P:=by
        refine ⟨?_,?_⟩
        · change (1+P.M*q z.val)^2+P.spin^2*(n z.val 2)^2*(q z.val)^2≠0
          have rr:0<1+P.M*q z.val:=add_pos_of_pos_of_nonneg one_pos (mul_nonneg P.mass_pos.le (inv_pos.mpr R₀).le)
          exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos rr) (mul_nonneg
            (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))).ne'
        · have B:=kn_actual_compact_radial_delta_positive_in_entire_Cartesian_exterior P z
          change knActualShiftedCompactDelta P (‖knActualCartesianSpatialCL z.val‖⁻¹)≠0
          rw [kn_actual_shifted_Cartesian_spatial_projection_is_published]
          exact B.ne'
      have F₀:= (kn_actual_compact_matrix_all_coefficients_smooth P i j).contDiffAt
          ((kn_actual_same_BL_compact_profile_has_genuine_far_room P).1.mem_nhds S)
      have Hs:ContDiffAt ℝ ∞ H z.val:=Q₀.prodMk Ns
      have e : (fun y=>knActualCompactWrittenMetric P y i j)=
          (fun y:ℝ×SpaceModel=>knActualCompactPhysicalMatrix P y i j)∘H:=by
        funext y
        change knActualCompactMetricSlots P (‖spatialOf y‖⁻¹)
          (WithLp.ofLp (originalActualEuclideanDirection (spatialOf y))) i j=_
        rw [←kn_actual_shifted_Cartesian_spatial_projection_is_published y]
        rfl
      rw [e]
      exact F₀.comp z.val Hs
    · let v (m:Ix4):Spatial:=WithLp.ofLp (p (eAxis m))
      let U₀ (m:Ix4) (y:E):KNModelVelocity:=knActualShiftedCartesianBLSlots (q y) (n y) (axisRead 0 (eAxis m)) (v m)
      have P₀ (m:Ix4):ContDiffAt ℝ ∞ (fun y=>spatialDot (n y) (v m)) z.val:=by
        unfold spatialDot
        simp only [Fin.sum_univ_three]
        exact (((N 0).mul contDiffAt_const).add ((N 1).mul contDiffAt_const)).add
          ((N 2).mul contDiffAt_const)
      have U₁ (m:Ix4) (a:Ix3):ContDiffAt ℝ ∞ (fun y=>(U₀ m y).2 a) z.val:=
        Q₀.mul (contDiffAt_const.sub ((P₀ m).mul (N a)))
      have H := kn_native_dyonic_bilinear_uses_only_smooth_scalar_rows P.spin Qe Qm z.val r
        (fun a y=>n y a) (fun _=>axisRead 0 (eAxis i)) (fun _=>axisRead 0 (eAxis j))
        (fun y=>spatialDot (n y) (v i)) (fun y=>spatialDot (n y) (v j))
        (fun a y=>(U₀ i y).2 a) (fun a y=>(U₀ j y).2 a) Rs N
        contDiffAt_const contDiffAt_const (P₀ i) (P₀ j) (U₁ i) (U₁ j)
        (add_pos R₀ P.mass_pos)
      exact H
  exact ⟨fun z Z=>(whole ⟨z,Z⟩).1.contDiffWithinAt,fun z Z=>(whole ⟨z,Z⟩).2.contDiffWithinAt⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_cartesian_original_g_and_F_coefficients_smooth_every_axis
