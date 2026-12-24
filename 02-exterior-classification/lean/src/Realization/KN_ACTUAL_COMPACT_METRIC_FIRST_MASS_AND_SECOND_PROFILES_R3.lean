import TOD2_REALIZATION_KN_ACTUAL_COMPACT_PROFILE_HAS_TRUE_FAR_ROOM_R4
import TOD2_REALIZATION_ACTUAL_WEIGHTED_MULTIPLICATIVE_JETS_IN_TRUE_FAR_ROOM

/-! In the exact compactified BL metric the time-time and spatial
linear monopoles have the same physical mass. The residuals factor
at the compact boundary, with smooth real coefficient functions. -/
namespace EMClassification.KNConverse
open Set Function Metric ConverseGlue
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000

def knActualShiftedCompactTimeMassResidual (P:Parameters) (q:ℝ) (n:Spatial) : ℝ :=
  (-(2*P.M^2+P.charge^2)-2*P.M*(P.M^2+P.spin^2*(n 2)^2)*q)/
    knActualShiftedCompactSigma P q n

def knActualShiftedCompactSpaceMassResidual (P:Parameters) (q:ℝ) (n:Spatial) (i j:Ix3) : ℝ :=
  (P.M^2+P.spin^2*(n 2)^2)*(if i=j then 1 else 0)+
    knActualShiftedCompactSigma P q n*(P.M^2-P.spin^2-P.charge^2)/knActualShiftedCompactDelta P q*n i*n j+
    P.spin^2*(1+q*(knActualShiftedCompactPotential P q/knActualShiftedCompactSigma P q n))*
      (actualAxisTangent n i*actualAxisTangent n j)

theorem kn_actual_shifted_compact_exact_mass_residuals
    (P:Parameters) (q:ℝ) (n:Spatial) (S:knActualShiftedCompactSigma P q n≠0) (i j:Ix3) :
    knActualShiftedCompactPotential P q/knActualShiftedCompactSigma P q n=
      2*P.M+q*knActualShiftedCompactTimeMassResidual P q n∧
    knActualShiftedCompactSpatialLinear P q n i j=
      (if i=j then 2*P.M else 0)+q*knActualShiftedCompactSpaceMassResidual P q n i j := by
  constructor
  · unfold knActualShiftedCompactTimeMassResidual
    field_simp [S]
    unfold knActualShiftedCompactPotential knActualShiftedCompactSigma
    ring
  · unfold knActualShiftedCompactSpatialLinear knActualShiftedCompactSpaceMassResidual
    dsimp only
    by_cases H:i=j
    all_goals simp only [H,ite_true,ite_false]
    all_goals ring

theorem kn_actual_shifted_mass_residual_profiles_smooth_in_true_far_room
    (P:Parameters) (i j:Ix3) :
    ContDiffOn ℝ ∞ (fun z:ℝ×SpaceModel=>knActualShiftedCompactTimeMassResidual P z.1 (WithLp.ofLp z.2))
      (knActualFarProfileRoom P) ∧
    ContDiffOn ℝ ∞ (fun z:ℝ×SpaceModel=>knActualShiftedCompactSpaceMassResidual P z.1 (WithLp.ofLp z.2) i j)
      (knActualFarProfileRoom P) := by
  let S:=fun z:ℝ×SpaceModel=>knActualShiftedCompactSigma P z.1 (WithLp.ofLp z.2)
  let D:=fun z:ℝ×SpaceModel=>knActualShiftedCompactDelta P z.1
  let A:=fun z:ℝ×SpaceModel=>knActualShiftedCompactPotential P z.1
  let W:=knActualFarProfileRoom P
  have Sq : ContDiff ℝ ∞ S:=by unfold S knActualShiftedCompactSigma; fun_prop
  have Dq : ContDiff ℝ ∞ D:=by unfold D knActualShiftedCompactDelta; fun_prop
  have Aq : ContDiff ℝ ∞ A:=by unfold A knActualShiftedCompactPotential; fun_prop
  have U (i:Ix3):ContDiff ℝ ∞ (fun z:ℝ×SpaceModel=>z.2 i):=by
    let L:SpaceModel→L[ℝ]ℝ:=EuclideanSpace.proj i
    exact L.contDiff.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ×SpaceModel→SpaceModel))
  have J (i:Ix3): ContDiff ℝ ∞ (fun z:ℝ×SpaceModel=>actualAxisTangent (WithLp.ofLp z.2) i):=by
    fin_cases i
    · exact (U 1).neg
    · exact U 0
    · exact contDiff_const
  have m : ContDiff ℝ ∞ (fun z:ℝ×SpaceModel=>P.M^2+P.spin^2*(z.2 2)^2):=
    contDiff_const.add (contDiff_const.mul ((U 2).pow 2))
  have Q : ContDiff ℝ ∞ (fun z:ℝ×SpaceModel=>z.1):=contDiff_fst
  have div : ContDiffOn ℝ ∞ (fun z=>A z/S z) W:=Aq.contDiffOn.div Sq.contDiffOn (fun _ h=>h.1)
  have R : ContDiffOn ℝ ∞ (fun z=>S z*(P.M^2-P.spin^2-P.charge^2)/D z) W:=
    (Sq.mul contDiff_const).contDiffOn.div Dq.contDiffOn (fun _ h=>h.2)
  constructor
  · exact (contDiff_const.sub ((contDiff_const.mul m).mul Q)).contDiffOn.div Sq.contDiffOn (fun _ h=>h.1)
  · exact (m.mul contDiff_const).contDiffOn.add
      ((R.mul (U i).contDiffOn).mul (U j).contDiffOn) |>.add
        ((contDiffOn_const.mul (contDiffOn_const.add (Q.contDiffOn.mul div))).mul
          ((J i).mul (J j)).contDiffOn)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_shifted_compact_exact_mass_residuals
#print axioms EMClassification.KNConverse.kn_actual_shifted_mass_residual_profiles_smooth_in_true_far_room
