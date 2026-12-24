import C30RLead14MinkowskiFuturePressureR2
import C30RLead14SameFilledADMLorentzFamilyR3
import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_CONORMAL_FLUX_R3

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

def c30rLead14OriginalConormal (p : SpaceModel) : SpaceTimeModel :=
  actualAxisRepack.symm (1,-p)

theorem c30rLead14_original_conormal_is_the_same_affine_slope_slice
    (u v : SpaceModel) (a b : ℝ) (ab : a+b=1) :
    c30rLead14OriginalConormal (a • u+b • v)=
      a • c30rLead14OriginalConormal u+b • c30rLead14OriginalConormal v := by
  unfold c30rLead14OriginalConormal
  apply actualAxisRepack.injective
  rw [map_add,map_smul,map_smul,actualAxisRepack.apply_symm_apply,
    actualAxisRepack.apply_symm_apply,actualAxisRepack.apply_symm_apply]
  apply Prod.ext
  · exact ab.symm.trans (by simp)
  · change -(a • u+b • v)=a • (-u)+b • (-v)
    rw [neg_add,smul_neg,smul_neg]

theorem c30rLead14_original_conormal_is_written_componentwise (p : SpaceModel) :
    (fun i=>c30rLead14OriginalConormal p i)=actualFillingTimeGraphConormal (fun i=>p i) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

theorem c30rLead14_filling_physical_pair_is_the_unchanged_matrix_action
    (M : Matrix Ix4 Ix4 ℝ) (u v : SpaceTimeModel) :
    actualFillingPair4 M u v=(fun i=>v i) ⬝ᵥ M.mulVec (fun i=>u i) := by
  unfold actualFillingPair4
  simp only [Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- At the same original physical center, the original pressure and
normal are read by one Lorentz chart on raised conormals. The
old stationary vector is not presumed timelike. -/
theorem c30rLead14_actual_original_inverse_reads_pressure_and_normal_in_one_future_sheet
    (G : Cov2) (x : SpaceTimeModel)
    (D : IsUnit (G x).det) (S : (G x).transpose=G x)
    (J : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (F : ∀ u v,actualFillingPair4 (G x) u v=graphMinkowskiPair (J u) (J v)) :
    ∃ E : SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀ p : SpaceModel,
      let θ := c30rLead14OriginalConormal p
      let P := stationaryGraphPressure G (fun _ i=>p i) x
      P= -graphMinkowskiPair (J (E (-θ))) (J (E (-θ))) ∧
      stationaryGraphNormalCoord G (fun _ i=>p i) x=(Real.sqrt P)⁻¹ • E (-θ) := by
  let M := G x
  let Q := M⁻¹
  have q : IsUnit Q.det := by
    have e : M.det*Q.det=1 := by
      rw [←Matrix.det_mul,Matrix.mul_nonsing_inv M D,Matrix.det_one]
    apply isUnit_iff_ne_zero.mpr
    intro K
    rw [K,mul_zero] at e
    exact zero_ne_one e
  obtain ⟨E,Er⟩ := c30rLead14_written_nonsingular_matrix_is_its_own_continuous_coordinate_equiv Q q
  refine ⟨E,?_⟩
  intro p θ P
  let a := actualFillingTimeGraphConormal (fun i=>p i)
  have t : (fun i=>θ i)=a := c30rLead14_original_conormal_is_written_componentwise p
  have r : (fun i=>E θ i)=Q.mulVec a := by
    rw [Er]
    change Q.mulVec (fun i=>θ i)=Q.mulVec a
    rw [t]
  have mx : M.mulVec (fun i=>E θ i)=a := by
    rw [r,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv M D,Matrix.one_mulVec]
  have A : actualFillingPair4 M (E θ) (E θ)=a ⬝ᵥ Q.mulVec a := by
    rw [c30rLead14_filling_physical_pair_is_the_unchanged_matrix_action,mx,r]
    exact dotProduct_comm _ _
  have Sym : Q.transpose=Q := by
    dsimp only [Q,M]
    rw [Matrix.transpose_nonsing_inv,S]
  refine ⟨?_,?_⟩
  · unfold P
    rw [actualFilling_true_pressure_same_full_conormal_quadratic G (fun _ i=>p i) x Sym]
    have B := F (E θ) (E θ)
    change actualFillingPair4 M (E θ) (E θ)=_ at B
    rw [A] at B
    rw [map_neg,map_neg,(c30rLead14_minkowski_sign_neg_read (J (E θ)) (J (E θ))).2.2]
    exact congrArg Neg.neg B
  · ext i
    rw [actualFilling_true_normal_same_full_conormal_raised, map_neg]
    have er := congrFun r i
    simp only [PiLp.smul_apply,PiLp.neg_apply,smul_eq_mul,er]
    ring

/-- At fixed inverse metric the future component of the actual
bounded gradient chamber is closed and convex, even in an
ergoregion, with its full pressure margin (not merely positivity). -/
theorem c30rLead14_actual_old_bounded_slope_future_chamber_is_compact_convex
    (Z : SpaceTimeModel≃L[ℝ]SpaceTimeModel) (m M : ℝ) (m₀ : 0≤m) :
    let S : Set SpaceModel := closedBall 0 M ∩
      {p | 0≤Z (-(c30rLead14OriginalConormal p)) 0 ∧
        m≤ -graphMinkowskiPair (Z (-(c30rLead14OriginalConormal p))) (Z (-(c30rLead14OriginalConormal p)))}
    IsCompact S∧Convex ℝ S := by
  intro S
  let V : Set SpaceTimeModel := {z | 0≤z 0∧m≤ -graphMinkowskiPair z z}
  let f : SpaceModel→SpaceTimeModel := fun p=>Z (-(c30rLead14OriginalConormal p))
  obtain ⟨Vc,Vv⟩ := c30rLead14_real_future_pressure_sheet_is_closed_convex m m₀
  have F : Continuous f := Z.continuous.comp
    ((actualAxisRepack.symm.continuous.comp (continuous_const.prodMk continuous_neg)).neg)
  change IsCompact (closedBall 0 M∩f ⁻¹' V)∧Convex ℝ (closedBall 0 M∩f ⁻¹' V)
  refine ⟨(isCompact_closedBall _ _).inter_right (Vc.preimage F),?_⟩
  intro p P q Q a b a₀ b₀ ab
  refine ⟨convex_closedBall _ _ P.1 Q.1 a₀ b₀ ab,?_⟩
  change f (a • p+b • q)∈V
  have e : f (a • p+b • q)=a • f p+b • f q := by
    simp only [f,c30rLead14_original_conormal_is_the_same_affine_slope_slice p q a b ab,neg_add,
      (smul_neg a (c30rLead14OriginalConormal p)).symm,
      (smul_neg b (c30rLead14OriginalConormal q)).symm,map_add,map_smul]
  rw [e]
  exact Vv P.2 Q.2 a₀ b₀ ab

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_actual_original_inverse_reads_pressure_and_normal_in_one_future_sheet
#print axioms EMClassification.Tod4.c30rLead14_actual_old_bounded_slope_future_chamber_is_compact_convex
