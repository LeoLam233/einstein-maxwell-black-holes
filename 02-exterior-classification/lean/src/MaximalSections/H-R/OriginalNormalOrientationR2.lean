import C30RLead14OriginalCovectorSheetR2
import C30RLead14WrittenConnectionR2

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

theorem c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator
    (G : Cov2) (x a b : SpaceTimeModel) (S : (G x).transpose=G x) :
    actualFillingPair4 (G x) a b=chartB G x a b := by
  have sym (i j : Ix4) : G x i j=G x j i :=
    congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M j i) S
  rw [c30rLead14_written_symm_of_same_matrix G x a b sym,chartB_eval]
  unfold actualFillingPair4
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Orientation measured by a single true tangent vector is the
sign of the exact conormal evaluation. The same reading persists
when freezing metric coefficients, because the covector is fixed. -/
theorem c30rLead14_actual_original_graph_orientation_is_its_unscaled_covector_read
    (G : Cov2) (x W : SpaceTimeModel) (p : SpaceModel)
    (S : (G x).transpose=G x) (D : IsUnit (G x).det)
    (P : 0<stationaryGraphPressure G (fun _ i=>p i) x) :
    0<((fun i=>c30rLead14OriginalConormal p i) ⬝ᵥ (fun i=>W i)) ↔
      chartB G x (stationaryGraphNormalCoord G (fun _ i=>p i) x) W<0 := by
  rw [actualGraph_written_same_physical_normal_lowering G (fun _ i=>p i) x S D,
    c30rLead14_original_conormal_is_written_componentwise p]
  change 0<(∑ i : Ix4,actualFillingTimeGraphConormal (fun j=>p j) i*W i) ↔
      (-∑ i : Ix4,actualFillingTimeGraphConormal (fun j=>p j) i*W i)/
        Real.sqrt (stationaryGraphPressure G (fun _ i=>p i) x)<0
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr P),zero_mul,neg_lt_zero]

theorem c30rLead14_anchor_future_direction_coorients_the_entire_true_frozen_pressure_sheet
    (G : Cov2) (x W : SpaceTimeModel) (p : SpaceModel) (S : (G x).transpose=G x)
    (D : IsUnit (G x).det) (P : 0<stationaryGraphPressure G (fun _ i=>p i) x)
    (E J : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (F : ∀ a b,actualFillingPair4 (G x) a b=graphMinkowskiPair (J a) (J b))
    (N : stationaryGraphNormalCoord G (fun _ i=>p i) x=
      (Real.sqrt (stationaryGraphPressure G (fun _ i=>p i) x))⁻¹ • E (-(c30rLead14OriginalConormal p)))
    (Wtime : chartB G x W W<0) (Wfuture : 0<J W 0)
    (sign : 0<((fun i=>c30rLead14OriginalConormal p i) ⬝ᵥ (fun i=>W i))) :
    0<J (E (-(c30rLead14OriginalConormal p))) 0 := by
  let n := stationaryGraphNormalCoord G (fun _ i=>p i) x
  have F' (a b : SpaceTimeModel) : chartB G x a b=graphMinkowskiPair (J a) (J b) :=
    (c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator G x a b S).symm.trans (F a b)
  have I : ((G x)⁻¹).transpose=(G x)⁻¹ := by rw [Matrix.transpose_nonsing_inv,S]
  have nn : chartB G x n n= -1 :=
    actualGraph_written_same_physical_normal_is_unit G (fun _ i=>p i) x S D I P
  have nw : chartB G x n W<0 :=
    (c30rLead14_actual_original_graph_orientation_is_its_unscaled_covector_read G x W p S D P).mp sign
  have a : graphMinkowskiPair (J n) (J n)<0 := by rw [←F',nn]; norm_num
  have b : graphMinkowskiPair (J W) (J W)<0 := (F' W W) ▸ Wtime
  have k : graphMinkowskiPair (J n) (J W)<0 := (F' n W) ▸ nw
  have Ntime : 0<J n 0 := by
    rcases c30rLead14_minkowski_negative_pair_has_the_same_time_sign (J n) (J W) a b k with H|H
    · exact H.1
    · exact (lt_asymm Wfuture H.2).elim
  change 0<J (stationaryGraphNormalCoord G (fun _ i=>p i) x) 0 at Ntime
  rw [N,map_smul,PiLp.smul_apply,smul_eq_mul] at Ntime
  by_contra! e
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Real.sqrt_nonneg _)) e)) Ntime

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_actual_original_graph_orientation_is_its_unscaled_covector_read
#print axioms EMClassification.Tod4.c30rLead14_anchor_future_direction_coorients_the_entire_true_frozen_pressure_sheet
