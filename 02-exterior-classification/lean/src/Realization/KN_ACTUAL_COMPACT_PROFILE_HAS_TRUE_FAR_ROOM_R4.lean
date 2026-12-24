import TOD2_REALIZATION_KN_ACTUAL_SHIFTED_CARTESIAN_COMPACT_COEFFICIENTS_R9
import TOD2_REALIZATION_ACTUAL_RADIUS_DIRECTION_COMPACT_PROFILE_WEIGHTED_JETS_R5

/-! The actual compactified BL denominators are bounded away from
zero on a single full-sphere compact room at the original end. -/
namespace EMClassification.KNConverse
open Set Function Metric ConverseGlue
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

def knActualFarProfileRoom (P:Parameters) : Set (ℝ×SpaceModel) :=
  {z|knActualShiftedCompactSigma P z.1 (WithLp.ofLp z.2)≠0∧knActualShiftedCompactDelta P z.1≠0}

theorem kn_actual_same_BL_compact_profile_has_genuine_far_room (P:Parameters) :
    IsOpen (knActualFarProfileRoom P)∧∃ε>0,
    (Icc (0:ℝ) ε ×ˢ sphere (0:SpaceModel) 1) ⊆ knActualFarProfileRoom P := by
  let S:=fun z:ℝ×SpaceModel=>knActualShiftedCompactSigma P z.1 (WithLp.ofLp z.2)
  let D:=fun z:ℝ×SpaceModel=>knActualShiftedCompactDelta P z.1
  have O : IsOpen (knActualFarProfileRoom P) := by
    have s : Continuous S := by unfold S knActualShiftedCompactSigma; fun_prop
    have d : Continuous D := by unfold D knActualShiftedCompactDelta; fun_prop
    exact (isOpen_ne_fun s continuous_const).inter (isOpen_ne_fun d continuous_const)
  let δ:=min (1:ℝ) (1/(2*(1+P.M+P.spin^2+P.charge^2+P.M^2)))
  have M:0<P.M:=P.mass_pos
  have T : 1≤1+P.M+P.spin^2+P.charge^2+P.M^2:=by nlinarith only [M,sq_nonneg P.spin,sq_nonneg P.charge,sq_nonneg P.M]
  have L : 0<δ:=lt_min zero_lt_one (one_div_pos.mpr (by positivity))
  refine ⟨O,δ,L,?_⟩
  rintro ⟨q,n⟩ ⟨Q,_N⟩
  change S (q,n)≠0∧D (q,n)≠0
  have q₀ : 0≤q:=Q.1
  have q1 : q≤1:=Q.2.trans (min_le_left _ _)
  have q2 : q≤1/(2*(1+P.M+P.spin^2+P.charge^2+P.M^2)):=Q.2.trans (min_le_right _ _)
  have sn : 0<S (q,n) := by
    unfold S knActualShiftedCompactSigma
    change 0<(1+P.M*q)^2+P.spin^2*(n 2)^2*q^2
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (add_pos_of_pos_of_nonneg one_pos (mul_nonneg M.le q₀)))
      (by positivity)
  have QD : 2*(1+P.M+P.spin^2+P.charge^2+P.M^2)*q≤1:=by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp q2
  have d0:(P.M^2-P.spin^2-P.charge^2)*q^2≤P.M^2*q:=by
    calc
      _≤P.M^2*q^2:=mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg P.spin,sq_nonneg P.charge]) (sq_nonneg _)
      _≤_:=mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg q₀ (sub_nonneg.mpr q1)]) (sq_nonneg _)
  have p0 : P.M^2*q≤1/2:=by
    nlinarith only [QD,mul_nonneg q₀ (show 0≤1+P.M+P.spin^2+P.charge^2 from by positivity)]
  exact ⟨sn.ne',ne_of_gt (show 0<D (q,n) by
    unfold D knActualShiftedCompactDelta; linarith only [d0,p0])⟩

theorem kn_actual_same_cartesian_compact_profiles_are_smooth
    (P:Parameters) (i j:Ix3) :
    ContDiffOn ℝ ∞ (fun z:ℝ×SpaceModel=>knActualShiftedCompactSpatialLinear P z.1 (WithLp.ofLp z.2) i j)
      (knActualFarProfileRoom P) ∧
    ContDiffOn ℝ ∞ (fun z:ℝ×SpaceModel=>knActualShiftedCompactMixedQuadratic P z.1 (WithLp.ofLp z.2) i)
      (knActualFarProfileRoom P) := by
  let S:=fun z:ℝ×SpaceModel=>knActualShiftedCompactSigma P z.1 (WithLp.ofLp z.2)
  let D:=fun z:ℝ×SpaceModel=>knActualShiftedCompactDelta P z.1
  let A:=fun z:ℝ×SpaceModel=>knActualShiftedCompactPotential P z.1
  let W:=knActualFarProfileRoom P
  have Sq : ContDiff ℝ ∞ S:=by unfold S knActualShiftedCompactSigma; fun_prop
  have Dq : ContDiff ℝ ∞ D:=by unfold D knActualShiftedCompactDelta; fun_prop
  have Aq : ContDiff ℝ ∞ A:=by unfold A knActualShiftedCompactPotential; fun_prop
  have sv : ContDiffOn ℝ ∞ (fun z=>A z/S z) W:=
    Aq.contDiffOn.div Sq.contDiffOn (fun _ z=>z.1)
  have dr : ContDiffOn ℝ ∞ (fun z=>S z*(P.M^2-P.spin^2-P.charge^2)/D z) W:=
    (Sq.mul contDiff_const).contDiffOn.div Dq.contDiffOn (fun _ z=>z.2)
  have Q : ContDiffOn ℝ ∞ (fun z:ℝ×SpaceModel=>z.1) W:=contDiff_fst.contDiffOn
  have ax (j:Ix3): ContDiffOn ℝ ∞
      (fun z:ℝ×SpaceModel=>actualAxisTangent (WithLp.ofLp z.2) j) W:=by
    have X (i:Ix3):ContDiff ℝ ∞ (fun z:ℝ×SpaceModel=>z.2 i):=by
      let L:SpaceModel→L[ℝ]ℝ:=EuclideanSpace.proj i
      exact L.contDiff.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ×SpaceModel→SpaceModel))
    fin_cases j
    · exact (X 1).neg.contDiffOn
    · exact (X 0).contDiffOn
    · exact contDiffOn_const
  have U (i:Ix3):ContDiff ℝ ∞ (fun z:ℝ×SpaceModel=>z.2 i):=by
      let L:SpaceModel→L[ℝ]ℝ:=EuclideanSpace.proj i
      exact L.contDiff.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ×SpaceModel→SpaceModel))
  have o : ContDiffOn ℝ ∞ (fun z=>1+z.1*(A z/S z)) W:=
    contDiffOn_const.add (Q.mul sv)
  constructor
  · let a:ℝ:=if i=j then 1 else 0
    have L : ContDiffOn ℝ ∞ (fun z:ℝ×SpaceModel=>(2*P.M+(P.M^2+P.spin^2*(z.2 2)^2)*z.1)*a) W:=by
      apply ContDiff.contDiffOn
      exact (contDiff_const.add ((contDiff_const.add (contDiff_const.mul ((U 2).pow 2))).mul contDiff_fst)).mul contDiff_const
    have S₁:=dr.mul ((U i).mul (U j)).contDiffOn
    have S₂:ContDiffOn ℝ ∞ (fun z=>P.spin^2*(1+z.1*(A z/S z))*
        (actualAxisTangent (WithLp.ofLp z.2) i*actualAxisTangent (WithLp.ofLp z.2) j)) W:=
      (contDiffOn_const.mul o).mul ((ax i).mul (ax j))
    convert L.add (Q.mul (S₁.add S₂)) using 1
    ext z
    unfold knActualShiftedCompactSpatialLinear A S D a
    dsimp only
    ring
  · have N : ContDiffOn ℝ ∞ (fun z=> -P.spin*(A z/S z)*actualAxisTangent (WithLp.ofLp z.2) i) W:=
      (contDiffOn_const.mul sv).mul (ax i)
    convert N using 1
    ext z
    unfold knActualShiftedCompactMixedQuadratic
    dsimp only [A,S]
    ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_same_BL_compact_profile_has_genuine_far_room
#print axioms EMClassification.KNConverse.kn_actual_same_cartesian_compact_profiles_are_smooth
