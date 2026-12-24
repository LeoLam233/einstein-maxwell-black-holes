import C30RTod5GenuineNativeTemporalCutoffHasBothExactPhysicalEndsR3

namespace EMClassification.Tod4
open Set Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

private theorem c30rTod5_zero_native_ADM_shear_really_is_the_identity (G : Matrix Ix4 Ix4 ℝ) (Z : Ix3→ℝ) :
    actualFillingADMShiftMatrix G Z 0=G := by
  have z : rankTerm (fun _ : Ix4=>(0:ℝ)) actualFillingADMTimeCovector=0 := by
    ext i j
    simp [rankTerm_slot]
  simp only [actualFillingADMShiftMatrix,actualRankMetric,actualRankA,zero_mul,one_smul,div_one,z,
    add_zero,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]

private theorem c30rTod5_actual_native_static_block_is_the_inverted_shear_of_the_same_physical_tensor
    (G : Matrix Ix4 Ix4 ℝ) (Gu : IsUnit G.det) (GS : G.transpose=G) (GT : (G⁻¹) 0 0<0)
    (F : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (FG : ∀ a b,actualFillingPair4 G a b=graphMinkowskiPair (F a) (F b)) :
    let P := actualFillingReadOriginalADMShift G
    let a := c30rTod5NativeTemporalEndSquaredLapse G
    let H := actualFillingAdaptedSpatialMetric G
    actualFillingADMShiftMatrix G P (-1)=c30rTod5ActualTimeSpatialBlock (-a) H := by
  intro P a H
  have R := (c30rTod5_the_actual_raw_temporal_tensor_recovers_its_own_squared_lapse_spatial_gram_and_shift_for_cutoff
    G Gu GS GT F FG).2.2.2
  change G=actualFillingADMShiftMatrix (c30rTod5ActualTimeSpatialBlock (-a) H) P 1 at R
  conv_lhs => rw [R]
  rw [actualFilling_true_original_ADM_shear_changes_only_the_same_shift_parameter,add_neg_cancel,
    c30rTod5_zero_native_ADM_shear_really_is_the_identity]

private theorem c30rTod5_written_mix_static_reads_the_same_weighted_endpoint_blocks
    (G H : Matrix Ix4 Ix4 ℝ) (χ : ℝ) :
    c30rTod5ActualTimeSpatialBlock (-c30rTod5NativeTemporalEndpointMixedSquaredLapse G H χ)
      (c30rTod5NativeTemporalEndpointMixedGram G H χ)=
    (1-χ) • c30rTod5ActualTimeSpatialBlock (-c30rTod5NativeTemporalEndSquaredLapse G)
      (actualFillingAdaptedSpatialMetric G)+
    χ • c30rTod5ActualTimeSpatialBlock (-c30rTod5NativeTemporalEndSquaredLapse H)
      (actualFillingAdaptedSpatialMetric H) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [c30rTod5ActualTimeSpatialBlock,c30rTod5NativeTemporalEndpointMixedGram,
      c30rTod5NativeTemporalEndpointMixedSquaredLapse,Fin.cases_zero,Fin.cases_succ,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_zero,add_zero,zero_add] <;> ring

/-- The REAL annular cutoff agrees on overlaps of the same physical
stationary cylinder, including in the whole shift homotopy. The
only overlap inputs are the actual endpoint tensors on that very
overlap and the same radial cutoff. The lapse-square, the Gram
and the shift identities are all recovered from them. Together
with smoothness and the two exact endpoints this registers the
transition in the literal signed doubled atlas. -/
theorem c30rTod5_the_actual_native_annular_cutoff_respects_the_real_stationary_overlap_at_every_shift_parameter
    (J : Matrix Ix3 Ix3 ℝ) (G H G' H' : Matrix Ix4 Ix4 ℝ)
    (χ μ : ℝ)
    (Gu : IsUnit G.det) (Hu : IsUnit H.det) (Gu' : IsUnit G'.det) (Hu' : IsUnit H'.det)
    (GS : G.transpose=G) (HS : H.transpose=H) (GS' : G'.transpose=G') (HS' : H'.transpose=H')
    (GT : (G⁻¹) 0 0<0) (HT : (H⁻¹) 0 0<0) (GT' : (G'⁻¹) 0 0<0) (HT' : (H'⁻¹) 0 0<0)
    (L M L' M' : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (gR : ∀ u v,actualFillingPair4 G u v=graphMinkowskiPair (L u) (L v))
    (hR : ∀ u v,actualFillingPair4 H u v=graphMinkowskiPair (M u) (M v))
    (gr : ∀ u v,actualFillingPair4 G' u v=graphMinkowskiPair (L' u) (L' v))
    (hr : ∀ u v,actualFillingPair4 H' u v=graphMinkowskiPair (M' u) (M' v))
    (g : G=(actualFillingStationaryBlock J).transpose*G'*actualFillingStationaryBlock J)
    (h : H=(actualFillingStationaryBlock J).transpose*H'*actualFillingStationaryBlock J) :
    let d := fun A B=>c30rTod5ActualTimeSpatialBlock
      (-c30rTod5NativeTemporalEndpointMixedSquaredLapse A B χ)
        (c30rTod5NativeTemporalEndpointMixedGram A B χ)
    let Z := fun A B=>c30rTod5NativeTemporalEndpointMixedShift A B χ
    let Q := actualFillingStationaryBlock J
    actualFillingADMShiftMatrix (d G H) (Z G H) μ=
      Q.transpose*actualFillingADMShiftMatrix (d G' H') (Z G' H') μ*Q := by
  intro d Z Q
  let P := actualFillingReadOriginalADMShift
  let R := fun A=>c30rTod5ActualTimeSpatialBlock (-c30rTod5NativeTemporalEndSquaredLapse A)
    (actualFillingAdaptedSpatialMetric A)
  obtain ⟨_,gZ⟩ := actualFilling_original_stationary_inverse_time_column_gives_its_same_spatial_shift_on_overlaps
    J G G' Gu.ne_zero Gu'.ne_zero g
  obtain ⟨_,hZ⟩ := actualFilling_original_stationary_inverse_time_column_gives_its_same_spatial_shift_on_overlaps
    J H H' Hu.ne_zero Hu'.ne_zero h
  have gS := actualFilling_ADM_family_same_stationary_metric_across_spatial_charts
    J G G' (P G) (P G') (-1) g gZ
  have hS := actualFilling_ADM_family_same_stationary_metric_across_spatial_charts
    J H H' (P H) (P H') (-1) h hZ
  rw [c30rTod5_actual_native_static_block_is_the_inverted_shear_of_the_same_physical_tensor G Gu GS GT L gR,
      c30rTod5_actual_native_static_block_is_the_inverted_shear_of_the_same_physical_tensor G' Gu' GS' GT' L' gr] at gS
  rw [c30rTod5_actual_native_static_block_is_the_inverted_shear_of_the_same_physical_tensor H Hu HS HT M hR,
      c30rTod5_actual_native_static_block_is_the_inverted_shear_of_the_same_physical_tensor H' Hu' HS' HT' M' hr] at hS
  have m : d G H=Q.transpose*d G' H'*Q := by
    change c30rTod5ActualTimeSpatialBlock _ _=Q.transpose*c30rTod5ActualTimeSpatialBlock _ _*Q
    rw [c30rTod5_written_mix_static_reads_the_same_weighted_endpoint_blocks,
      c30rTod5_written_mix_static_reads_the_same_weighted_endpoint_blocks,gS,hS]
    simp only [Q,Matrix.mul_add,Matrix.add_mul,mul_smul_comm,smul_mul_assoc]
  have z : J.mulVec (Z G H)=Z G' H' := by
    change J.mulVec ((1-χ) • P G+χ • P H)=(1-χ) • P G'+χ • P H'
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,gZ,hZ]
  exact actualFilling_ADM_family_same_stationary_metric_across_spatial_charts
    J (d G H) (d G' H') (Z G H) (Z G' H') μ m z

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_native_annular_cutoff_respects_the_real_stationary_overlap_at_every_shift_parameter
