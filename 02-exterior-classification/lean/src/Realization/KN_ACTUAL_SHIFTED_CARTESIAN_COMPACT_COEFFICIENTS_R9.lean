import TOD2_REALIZATION_KN_ACTUAL_COMPACT_AF_MONOPOLES_R3
import TOD2_REALIZATION_KN_ACTUAL_SHIFTED_CARTESIAN_RADIUS_HOMEOMORPH_R2

/-! Closed compactification of the genuine BL far metric in the
same shifted Cartesian marking r-M, not another radial variable.
The normalized angular direction remains valid on both axes. -/
namespace EMClassification.KNConverse
open Set Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1470000

def knActualShiftedCompactSigma (P:Parameters) (q:ℝ) (n:Spatial) : ℝ :=
  (1+P.M*q)^2+P.spin^2*(n 2)^2*q^2

def knActualShiftedCompactDelta (P:Parameters) (q:ℝ) : ℝ :=
  1-(P.M^2-P.spin^2-P.charge^2)*q^2

def knActualShiftedCompactPotential (P:Parameters) (q:ℝ) : ℝ :=
  2*P.M+(2*P.M^2-P.charge^2)*q

def knActualShiftedCompactSpatialLinear (P:Parameters) (q:ℝ) (n:Spatial) (i j:Ix3) : ℝ :=
  let S:=knActualShiftedCompactSigma P q n
  let D:=knActualShiftedCompactDelta P q
  let U:=knActualShiftedCompactPotential P q
  let d:ℝ:=if i=j then 1 else 0
  (2*P.M+(P.M^2+P.spin^2*(n 2)^2)*q)*d+
    q*(S*(P.M^2-P.spin^2-P.charge^2)/D*
      (n i*n j)+P.spin^2*(1+q*U/S)*(actualAxisTangent n i*actualAxisTangent n j))

def knActualShiftedCompactMixedQuadratic (P:Parameters) (q:ℝ) (n:Spatial) (i:Ix3) : ℝ :=
  -P.spin*knActualShiftedCompactPotential P q/knActualShiftedCompactSigma P q n*actualAxisTangent n i

theorem kn_actual_shifted_compact_reconstructs_same_BL_scalars
    (P:Parameters) (q:ℝ) (n:Spatial) (Q:q≠0) (N:spatialDot n n=1) :
    let r:=P.M+q⁻¹
    q^2*sigma P r (actualAxisSquare n)=knActualShiftedCompactSigma P q n∧
    q^2*radialDelta P r=knActualShiftedCompactDelta P q∧
    q^2*(2*P.M*r-P.charge^2)=q*knActualShiftedCompactPotential P q := by
  intro r
  unfold sigma radialDelta radialA knActualShiftedCompactSigma knActualShiftedCompactDelta
    knActualShiftedCompactPotential actualAxisSquare
  dsimp only [r]
  constructor
  · have L : 1-(n 0)^2-(n 1)^2=(n 2)^2:=by
      unfold spatialDot at N
      simp only [Fin.sum_univ_three,←pow_two] at N
      linarith only [N]
    rw [show n 0^2+n 1^2=1-(n 2)^2 from by linarith only [L]]
    field_simp [Q]
    ring
  · constructor <;> field_simp [Q] <;> ring

theorem kn_actual_shifted_cartesian_full_h_exact_compactified_difference
    (P:Parameters) (q:ℝ) (n:Spatial) (D₀:knActualShiftedCompactDelta P q≠0)
    (i j:Ix3) :
    let S:=knActualShiftedCompactSigma P q n
    let D:=knActualShiftedCompactDelta P q
    let U:=knActualShiftedCompactPotential P q
    let d:ℝ:=if i=j then 1 else 0
    S*d+(S/D-S)*(n i*n j)+P.spin^2*q^2*(1+q*U/S)*(actualAxisTangent n i*actualAxisTangent n j)
      =d+q*knActualShiftedCompactSpatialLinear P q n i j := by
  intro S D U d
  have GG : S/D-S=q^2*S*(P.M^2-P.spin^2-P.charge^2)/D:=by
    have hD : D≠0:=D₀
    field_simp [hD]
    unfold D knActualShiftedCompactDelta
    ring
  rw [GG]
  unfold knActualShiftedCompactSpatialLinear
  change S*d+q^2*S*(P.M^2-P.spin^2-P.charge^2)/D*(n i*n j)+_=
    d+q*((2*P.M+(P.M^2+P.spin^2*(n 2)^2)*q)*d+
      q*(S*(P.M^2-P.spin^2-P.charge^2)/D*(n i*n j)+P.spin^2*(1+q*U/S)*(actualAxisTangent n i*actualAxisTangent n j)))
  rw [show S=1+q*(2*P.M+(P.M^2+P.spin^2*(n 2)^2)*q) from by
    unfold S knActualShiftedCompactSigma; ring]
  ring

theorem kn_actual_shifted_cartesian_compact_coefficients_mass_and_spin_reads
    (P:Parameters) (n:Spatial) (i j:Ix3) :
    knActualShiftedCompactSigma P 0 n=1∧knActualShiftedCompactDelta P 0=1∧
    knActualShiftedCompactSpatialLinear P 0 n i j=(if i=j then 2*P.M else 0)∧
    knActualShiftedCompactMixedQuadratic P 0 n i= -2*P.M*P.spin*actualAxisTangent n i := by
  by_cases A:i=j
  all_goals simp [knActualShiftedCompactSigma,knActualShiftedCompactDelta,knActualShiftedCompactSpatialLinear,
      knActualShiftedCompactMixedQuadratic,knActualShiftedCompactPotential,A,sub_zero]
  all_goals exact Or.inl (mul_comm _ _)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_shifted_compact_reconstructs_same_BL_scalars
#print axioms EMClassification.KNConverse.kn_actual_shifted_cartesian_full_h_exact_compactified_difference
#print axioms EMClassification.KNConverse.kn_actual_shifted_cartesian_compact_coefficients_mass_and_spin_reads
