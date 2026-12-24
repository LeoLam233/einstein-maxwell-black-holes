
import TOD2_REALIZATION_KN_ACTUAL_Q_TO_SAME_CARTESIAN_HODGE_NONPOLAR_R4_M1
import TOD2_REALIZATION_KN_ACTUAL_ALL_CARTESIAN_METRIC_AND_FARADAY_SMOOTH_R3
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_NONPOLAR_DENSE_ALL_RADIAL_CARRIERS
import TOD4_ACTUAL_DUAL_JETS_R5

/-! Extend the same physical oriented Q identity to the whole
native exterior by continuity, retaining the original two poles. -/
namespace EMClassification.KNConverse
open Set Function Filter Topology TopologicalSpace ConverseGlue Tod4
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2310000
local notation "E" => SpaceTimeModel

theorem kn_actual_same_Cartesian_Faraday_physical_dual_rotates_both_charges_everywhere
    (P:Parameters) (Qe Qm:ℝ) (y:knActualShiftedFourCartesianOpen P) :
    physicalPointDual (knActualCompactWrittenMetric P y.val) (knActualCartesianWrittenFaraday P Qe Qm y.val) 1=
      knActualCartesianWrittenFaraday P (-Qm) Qe y.val := by
  let U:=knActualShiftedFourCartesianOpen P
  let X:=KNExteriorCarrier P
  let N:Set X:={x| |x.2.2.val 2|<1}
  let b:=knActualCartesianWrite P
  let f:=fun x:X=>(b x).val
  let G:=knActualCompactWrittenMetric P
  let F:=knActualCartesianWrittenFaraday P Qe Qm
  let K:=knActualCartesianWrittenFaraday P (-Qm) Qe
  have fC:Continuous f:=continuous_subtype_val.comp b.continuous
  have GD (i j:Ix4):ContDiffOn ℝ ∞ (fun z=>G z i j) (U:Set E):=
    (kn_actual_cartesian_original_g_and_F_coefficients_smooth_every_axis P Qe Qm i j).1
  have FD (i j:Ix4):ContDiffOn ℝ ∞ (fun z=>F z i j) (U:Set E):=
    (kn_actual_cartesian_original_g_and_F_coefficients_smooth_every_axis P Qe Qm i j).2
  have KD (i j:Ix4):ContDiffOn ℝ ∞ (fun z=>K z i j) (U:Set E):=
    (kn_actual_cartesian_original_g_and_F_coefficients_smooth_every_axis P (-Qm) Qe i j).2
  have GI (i j:Ix4):ContDiffOn ℝ ∞ (fun z=>((G z)⁻¹) i j) (U:Set E):=
    actualMatrix_inverse_coefficient_contDiffOn U G GD
      (fun z Z=>(kn_actual_same_Cartesian_written_metric_true_det_negative P ⟨z,Z⟩).ne) i j
  have Hc (i j:Ix4) (z:U) : ContinuousAt (fun w=>physicalPointDual (G w) (F w) 1 i j) z.val:=by
    have D := (actualMatrix_det_contDiffOn U G GD).contDiffAt (U.isOpen.mem_nhds z.property)
    have d : DifferentiableAt ℝ (fun w=>(G w).det) z.val:=D.differentiableAt (by simp)
    have hdet:(G z.val).det<0:=kn_actual_same_Cartesian_written_metric_true_det_negative P z
    have hS : DifferentiableAt ℝ (fun w=>Real.sqrt (-(G w).det)) z.val:=
      d.neg.sqrt (neg_ne_zero.mpr hdet.ne)
    have S : DifferentiableAt ℝ (fun w=>Real.sqrt (-(G w).det)/2) z.val:=by
      simpa only [div_eq_mul_inv,mul_comm] using hS.const_mul ((2:ℝ)⁻¹)
    have R (a b:Ix4) : DifferentiableAt ℝ (fun w=>raiseTwo G F w a b) z.val:=by
      unfold raiseTwo
      apply DifferentiableAt.fun_sum
      intro c _
      apply DifferentiableAt.fun_sum
      intro d _
      let h:=U.isOpen.mem_nhds z.property
      exact ((((GI a c).contDiffAt h).differentiableAt (by simp)).mul
        (((GI b d).contDiffAt h).differentiableAt (by simp))).mul
          (((FD c d).contDiffAt h).differentiableAt (by simp))
    simp_rw [physicalPointDual_eq_coord G F,one_mul]
    apply DifferentiableAt.continuousAt (𝕜:=ℝ)
    unfold hodgeTwo
    apply S.mul
    apply DifferentiableAt.fun_sum
    intro a _
    apply DifferentiableAt.fun_sum
    intro b _
    exact (R a b).const_mul _
  have eq (x:X) (X₀:x∈N):
      physicalPointDual (G (f x)) (F (f x)) 1=K (f x):=by
    obtain ⟨p,rfl⟩:=kn_actual_native_Q_reaches_every_original_nonpolar_stationary_point (knExteriorOpenRadial P) x X₀
    exact kn_actual_Q_image_in_original_Cartesian_has_true_dyonic_Hodge P Qe Qm p
  have nd:Dense N:=kn_actual_native_nonpolar_is_dense_at_every_true_radius (knExteriorOpenRadial P)
  ext i j
  have A:Continuous (fun x:X=>physicalPointDual (G (f x)) (F (f x)) 1 i j):=
    continuous_iff_continuousAt.mpr (fun x=>
      (show ContinuousAt (fun w:E=>physicalPointDual (G w) (F w) 1 i j) (f x) from Hc i j (b x)).comp
        (show ContinuousAt f x from fC.continuousAt))
  have B:Continuous (fun x:X=>K (f x) i j):=
    continuous_iff_continuousAt.mpr (fun x=>
      (show ContinuousAt (fun w:E=>K w i j) (f x) from
        ((KD i j).contDiffAt (U.isOpen.mem_nhds (b x).property)).continuousAt).comp
          (show ContinuousAt f x from fC.continuousAt))
  have Cl : IsClosed {x:X|physicalPointDual (G (f x)) (F (f x)) 1 i j=K (f x) i j}:=isClosed_eq A B
  have D : N⊆{x:X|physicalPointDual (G (f x)) (F (f x)) 1 i j=K (f x) i j}:=
    fun x X₀=>congrArg (fun T:FourMatrix=>T i j) (eq x X₀)
  have E₀:=closure_minimal D Cl (nd (b.symm y))
  change physicalPointDual (G (f (b.symm y))) (F (f (b.symm y))) 1 i j=K (f (b.symm y)) i j at E₀
  have Y:f (b.symm y)=y.val:=congrArg Subtype.val (b.apply_symm_apply y)
  rw [Y] at E₀
  exact E₀

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_same_Cartesian_Faraday_physical_dual_rotates_both_charges_everywhere
