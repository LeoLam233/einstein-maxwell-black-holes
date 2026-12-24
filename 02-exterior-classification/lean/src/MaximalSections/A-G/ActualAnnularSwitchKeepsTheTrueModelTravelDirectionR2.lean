import C30RTod5GenuineNativeTemporalCutoffHasBothExactPhysicalEndsR3
import C30RTod5TrueScaledAnnuliKeepTheirOwnTemporalClockAndNativeUnitsR3

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric
open Tod3.SpinClifford Tod3.StationaryTransform
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section

theorem c30rTod5_the_actual_native_end_cutoff_fixes_its_model_for_every_weight
    (M : C30RTod5AnnulusTensor) (α : ℝ)
    (d : IsUnit M.det) (ms : M.transpose=M) (t : (M⁻¹) 0 0<0)
    (A : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (read : ∀ u v,actualFillingPair4 M u v=graphMinkowskiPair (A u) (A v)) :
    c30rTod5GenuineNativeTemporalCutoff M M α=M := by
  have r := (c30rTod5_the_actual_raw_temporal_tensor_recovers_its_own_squared_lapse_spatial_gram_and_shift_for_cutoff
    M d ms t A read).2.2.2
  have a : c30rTod5NativeTemporalEndpointMixedSquaredLapse M M α=c30rTod5NativeTemporalEndSquaredLapse M := by
    unfold c30rTod5NativeTemporalEndpointMixedSquaredLapse
    ring
  have h : c30rTod5NativeTemporalEndpointMixedGram M M α=actualFillingAdaptedSpatialMetric M := by
    ext i j
    simp only [c30rTod5NativeTemporalEndpointMixedGram,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  have z : c30rTod5NativeTemporalEndpointMixedShift M M α=actualFillingReadOriginalADMShift M := by
    funext i
    unfold c30rTod5NativeTemporalEndpointMixedShift
    ring
  unfold c30rTod5GenuineNativeTemporalCutoff
  rw [a,h,z]
  exact r.symm

/-- A direction constructed from the actual end model (its future
normal, or that normal plus or minus a small true radial tangent)
survives the actual ADM interpolation to the original physical
metric. Compactness includes the whole permitted range of the cutoff,
so there is one radius price, not one per phase, angle, or cutoff.
The proof uses the *same* local annular switch. -/
theorem c30rTod5_one_true_scaled_model_margin_pays_the_actual_filled_annulus_path
    {B : Type*} [TopologicalSpace B] (K : Set B) (Kc : IsCompact K)
    (M : B→C30RTod5AnnulusTensor) (V : B→SpaceTimeModel)
    (Mc : ContinuousOn M K) (Vc : ContinuousOn V K)
    (model : ∀ p∈K,
      (M p).det<0 ∧ (M p).transpose=M p ∧ ((M p)⁻¹) 0 0<0 ∧
      ∃ A : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ u v,actualFillingPair4 (M p) u v=graphMinkowskiPair (A u) (A v))
    (timelike : ∀ p∈K,actualFillingPair4 (M p) (V p) (V p)<0) :
    ∃ ε>0,∀ p∈K,∀ (G : C30RTod5AnnulusTensor) (χ : ℝ), χ∈Icc (0:ℝ) 1→dist G (M p)<ε→
      G.det<0 ∧ (G⁻¹) 0 0<0 ∧
      actualFillingPair4 (c30rTod5GenuineNativeTemporalCutoff G (M p) χ) (V p) (V p)<0 := by
  let E := C30RTod5AnnulusTensor×C30RTod5AnnulusTensor×ℝ×SpaceTimeModel
  let H (z : E) := z.2.1
  let G (z : E) := z.1
  let χ (z : E) := z.2.2.1
  let v (z : E) := z.2.2.2
  let gDet (z : E) := (G z).det
  let hDet (z : E) := (H z).det
  let gMin (z : E) := (actualFillingAdaptedSpatialMetric (G z)).det
  let hMin (z : E) := (actualFillingAdaptedSpatialMetric (H z)).det
  have GD : Continuous gDet := by unfold gDet G; fun_prop
  have HD : Continuous hDet := by unfold hDet H; fun_prop
  have ss : Continuous (fun t : C30RTod5AnnulusTensor=>actualFillingAdaptedSpatialMetric t) := by
    unfold actualFillingAdaptedSpatialMetric
    fun_prop
  have det : Continuous (fun t : Matrix Ix3 Ix3 ℝ=>t.det) := by fun_prop
  have GM : Continuous gMin := det.comp (ss.comp continuous_fst)
  have HM : Continuous hMin := det.comp (ss.comp (continuous_fst.comp continuous_snd))
  let U : Set E := (gDet ⁻¹' Iio (0:ℝ)) ∩ (hDet ⁻¹' Iio (0:ℝ)) ∩
    ((gMin ⁻¹' Ioi (0:ℝ)) ∩ (hMin ⁻¹' Ioi (0:ℝ)))
  have Uo : IsOpen U :=
    ((isOpen_Iio.preimage GD).inter (isOpen_Iio.preimage HD)).inter
      ((isOpen_Ioi.preimage GM).inter (isOpen_Ioi.preimage HM))
  have clock (A : C30RTod5AnnulusTensor) (d : A.det<0)
      (m : 0<(actualFillingAdaptedSpatialMetric A).det) : (A⁻¹) 0 0<0 := by
    rw [actualFilling_adapted_spatial_det_same_pressure _ (isUnit_iff_ne_zero.mpr d.ne)] at m
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos h d.le)) m
  have GT (z : E) (Z : z∈U) : ((G z)⁻¹) 0 0<0 := clock _ Z.1.1 Z.2.1
  have HT (z : E) (Z : z∈U) : ((H z)⁻¹) 0 0<0 := clock _ Z.1.2 Z.2.2
  let entry (i j : Ix4) : C30RTod5AnnulusTensor→L[ℝ]ℝ :=
    (ContinuousLinearMap.proj j : (Ix4→ℝ)→L[ℝ]ℝ).comp (ContinuousLinearMap.proj i)
  have fg : ContDiff ℝ ∞ G := (show ContDiff ℝ ∞
    (Prod.fst : C30RTod5AnnulusTensor×(C30RTod5AnnulusTensor×ℝ×SpaceTimeModel)→C30RTod5AnnulusTensor)
    from contDiff_fst)
  have fh : ContDiff ℝ ∞ H :=
    (show ContDiff ℝ ∞ (Prod.fst : (C30RTod5AnnulusTensor×ℝ×SpaceTimeModel)→C30RTod5AnnulusTensor) from
      contDiff_fst).comp contDiff_snd
  have gS (i j : Ix4) : ContDiffOn ℝ ∞ (fun z : E=>G z i j) U :=
    ((entry i j).contDiff.comp fg).contDiffOn
  have hS (i j : Ix4) : ContDiffOn ℝ ∞ (fun z : E=>H z i j) U :=
    ((entry i j).contDiff.comp fh).contDiffOn
  have χS : ContDiffOn ℝ ∞ χ U :=
    (((show ContDiff ℝ ∞ (Prod.fst : (ℝ×SpaceTimeModel)→ℝ) from contDiff_fst).comp
      (show ContDiff ℝ ∞ (Prod.snd : (C30RTod5AnnulusTensor×ℝ×SpaceTimeModel)→ℝ×SpaceTimeModel) from contDiff_snd)).comp
        (show ContDiff ℝ ∞ (Prod.snd : E→C30RTod5AnnulusTensor×ℝ×SpaceTimeModel) from contDiff_snd)).contDiffOn
  have GS := c30rTod5_the_same_true_end_switch_is_smooth_in_all_parameters_and_all_written_columns
    U G H χ χS gS hS (fun _ Z=>ne_of_lt Z.1.1) (fun _ Z=>ne_of_lt Z.1.2) GT HT
  have vC (i : Ix4) : ContinuousOn (fun z : E=>v z i) U :=
    (((show SpaceTimeModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix4=>ℝ) i).continuous).comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousOn
  let T (z : E) := actualFillingPair4 (c30rTod5GenuineNativeTemporalCutoff (G z) (H z) (χ z)) (v z) (v z)
  have TC : ContinuousOn T U := by
    unfold T actualFillingPair4
    exact continuousOn_finset_sum _ (fun i _=>
      (continuousOn_finset_sum _ (fun j _=>(GS i j).continuousOn.mul (vC j))).mul (vC i))
  let O := U∩T⁻¹' Iio (0:ℝ)
  have Oo : IsOpen O := TC.isOpen_inter_preimage Uo isOpen_Iio
  let A : B×ℝ→E := fun z=>(M z.1,M z.1,z.2,V z.1)
  let W := K×ˢ(Icc (0:ℝ) 1)
  have WA : ContinuousOn A W := by
    have P : ContinuousOn (fun z : B×ℝ=>M z.1) W := Mc.comp continuous_fst.continuousOn (fun _ W=>W.1)
    have Q : ContinuousOn (fun z : B×ℝ=>V z.1) W := Vc.comp continuous_fst.continuousOn (fun _ W=>W.1)
    exact P.prodMk (P.prodMk (continuous_snd.continuousOn.prodMk Q))
  have AO : A '' W⊆O := by
    rintro _ ⟨⟨p,r⟩,Z,rfl⟩
    obtain ⟨D,sy,tm,L,LV⟩ := model p Z.1
    have mi : 0<(actualFillingAdaptedSpatialMetric (M p)).det := by
      rw [actualFilling_adapted_spatial_det_same_pressure _ (isUnit_iff_ne_zero.mpr D.ne)]
      exact mul_pos_of_neg_of_neg tm D
    refine ⟨⟨⟨D,D⟩,⟨mi,mi⟩⟩,?_⟩
    change actualFillingPair4 (c30rTod5GenuineNativeTemporalCutoff (M p) (M p) r) (V p) (V p)<0
    rw [c30rTod5_the_actual_native_end_cutoff_fixes_its_model_for_every_weight (M p) r
      (isUnit_iff_ne_zero.mpr D.ne) sy tm L LV]
    exact timelike p Z.1
  obtain ⟨ε,eP,X⟩ := ((Kc.prod isCompact_Icc).image_of_continuousOn WA).exists_thickening_subset_open Oo AO
  refine ⟨ε,eP,?_⟩
  intro p P J χ χI D
  have AS : A (p,χ)∈A '' W := mem_image_of_mem A ⟨P,χI⟩
  let Z : E := (J,M p,χ,V p)
  have zz : dist Z (A (p,χ))<ε := by
    change dist (J,(M p,χ,V p)) (M p,(M p,χ,V p))<ε
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
    exact D
  have ZO : Z∈O := X (ball_subset_thickening AS ε (mem_ball.mpr zz))
  exact ⟨ZO.1.1.1,GT Z ZO.1,ZO.2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_native_end_cutoff_fixes_its_model_for_every_weight
#print axioms EMClassification.Tod4.c30rTod5_one_true_scaled_model_margin_pays_the_actual_filled_annulus_path
