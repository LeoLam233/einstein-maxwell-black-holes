
import C30RTod5TheTrueNonlinearOuterFlatSwitchKeepsUniformOldPressureAndEveryFasterPhysicalMixedInverseColumnR3
import C30RTod5TheActualCanonicalCartesianOuterModelHasOnePhysicalNegativeTimeMarginOnEveryClosedPositiveBand

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric
open Tod3.SpinClifford Tod3.StationaryTransform
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 0 in
/-- The compact parameter family is fixed before any Cartesian radius
or cutoff is chosen. The matrix comparison and the time-shift contraction
are for the literal nonlinear ADM interpolation, not entrywise blending. -/
theorem c30rTod5_one_compact_family_of_true_temporal_flat_models_pays_a_uniform_native_det_and_inverse_tolerance_and_contracts_the_actual_mix
    {T:Type*}[TopologicalSpace T](S:Set T)(SC:IsCompact S)
    (M:T→C30RTod5AnnulusTensor)(MC:ContinuousOn M S)
    (MD:∀s∈S,(M s).det<0)(MS:∀s∈S,(M s).transpose=M s)
    (MT:∀s∈S,((M s)⁻¹) 0 0<0)(MF:∀s∈S,∀i:Ix3,((M s)⁻¹) i.succ 0=0)
    (ML:∀s∈S,∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀u v,actualFillingPair4 (M s) u v=graphMinkowskiPair (L u) (L v))
    (tol:ℝ)(tp:0<tol):
    ∃ε>0,∀s∈S,∀(G:C30RTod5AnnulusTensor)(χ:ℝ),χ∈Icc (0:ℝ) 1→dist G (M s)<ε→
      let F:=c30rTod5GenuineNativeTemporalCutoff G (M s) χ
      G.det<0 ∧ (G⁻¹) 0 0<0 ∧ F.det<0 ∧ (F⁻¹) 0 0<0 ∧
      |F.det-(M s).det|<tol ∧ (∀i j,|(F⁻¹) i j-((M s)⁻¹) i j|<tol) ∧
      (∀i:Ix3,|(F⁻¹) i.succ 0|≤|(G⁻¹) i.succ 0|):=by
  let E:=C30RTod5AnnulusTensor×C30RTod5AnnulusTensor×ℝ
  let G:E→C30RTod5AnnulusTensor:=Prod.fst
  let N:E→C30RTod5AnnulusTensor:=fun z=>z.2.1
  let χ:E→ℝ:=fun z=>z.2.2
  let F:E→C30RTod5AnnulusTensor:=fun z=>c30rTod5GenuineNativeTemporalCutoff (G z) (N z) (χ z)
  let good:C30RTod5AnnulusTensor→Prop:=fun G=>G.det<0 ∧ 0<(actualFillingAdaptedSpatialMetric G).det
  have go:IsOpen {x:C30RTod5AnnulusTensor|good x}:=
    (isOpen_Iio.preimage (by fun_prop : Continuous (fun x:C30RTod5AnnulusTensor=>x.det))).inter
      (isOpen_Ioi.preimage (by unfold actualFillingAdaptedSpatialMetric; fun_prop :
        Continuous (fun x:C30RTod5AnnulusTensor=>(actualFillingAdaptedSpatialMetric x).det)))
  let U:Set E:={z|good (G z)}∩{z|good (N z)}
  have Uo:IsOpen U:=(go.preimage continuous_fst).inter (go.preimage (continuous_fst.comp continuous_snd))
  have temp (A:C30RTod5AnnulusTensor)(H:good A):(A⁻¹) 0 0<0:=by
    have d:0<(actualFillingAdaptedSpatialMetric A).det:=H.2
    rw [actualFilling_adapted_spatial_det_same_pressure _ (isUnit_iff_ne_zero.mpr H.1.ne)] at d
    by_contra! v
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos v H.1.le)) d
  let entry(i j:Ix4):C30RTod5AnnulusTensor→L[ℝ]ℝ:=
    (ContinuousLinearMap.proj j:(Ix4→ℝ)→L[ℝ]ℝ).comp (ContinuousLinearMap.proj i)
  have gS(i j:Ix4):ContDiffOn ℝ ∞ (fun z:E=>G z i j) U:=((entry i j).contDiff.comp contDiff_fst).contDiffOn
  have nS(i j:Ix4):ContDiffOn ℝ ∞ (fun z:E=>N z i j) U:=
    ((entry i j).contDiff.comp contDiff_snd.fst).contDiffOn
  have fS(i j:Ix4):ContDiffOn ℝ ∞ (fun z:E=>F z i j) U:=
    c30rTod5_the_same_true_end_switch_is_smooth_in_all_parameters_and_all_written_columns
      U G N χ contDiff_snd.snd.contDiffOn gS nS
      (fun z h=>h.1.1.ne) (fun z h=>h.2.1.ne) (fun z h=>temp _ h.1) (fun z h=>temp _ h.2) i j
  have FC:ContinuousOn F U:=continuousOn_pi.mpr (fun i=>continuousOn_pi.mpr (fun j=>(fS i j).continuousOn))
  have fd:ContinuousOn (fun z:E=>(F z).det) U:=
    (by fun_prop : Continuous (fun x:C30RTod5AnnulusTensor=>x.det)).comp_continuousOn FC
  have nd:ContinuousOn (fun z:E=>(N z).det) U:=by unfold N;fun_prop
  let V:=U∩(fun z:E=>(F z).det)⁻¹' Iio (0:ℝ)
  have Vo:IsOpen V:=fd.isOpen_inter_preimage Uo isOpen_Iio
  have fi(i j:Ix4):ContinuousOn (fun z:E=>(F z)⁻¹ i j) V:=
    (actualMatrix_inverse_coefficient_contDiffOn V F (fun i j=>(fS i j).mono inter_subset_left)
      (fun z h=>(show (F z).det<0 from h.2).ne) i j).continuousOn
  have ni(i j:Ix4):ContinuousOn (fun z:E=>(N z)⁻¹ i j) V:=
    (actualMatrix_inverse_coefficient_contDiffOn V N (fun i j=>(nS i j).mono inter_subset_left)
      (fun z h=>(show (N z).det<0 from h.1.2.1).ne) i j).continuousOn
  let error:Fin 1⊕(Ix4×Ix4)→E→ℝ:=Sum.elim (fun _ z=>|(F z).det-(N z).det|)
    (fun ij z=>|(F z)⁻¹ ij.1 ij.2-(N z)⁻¹ ij.1 ij.2|)
  have ec(i:Fin 1⊕(Ix4×Ix4)):ContinuousOn (error i) V:=by
    cases i with
    | inl i=>exact continuous_abs.comp_continuousOn ((fd.sub nd).mono inter_subset_left)
    | inr i=>exact continuous_abs.comp_continuousOn ((fi i.1 i.2).sub (ni i.1 i.2))
  let Vt:=V∩(fun z:E=>(F z)⁻¹ 0 0)⁻¹' Iio (0:ℝ)
  have Vto:IsOpen Vt:=(fi 0 0).isOpen_inter_preimage Vo isOpen_Iio
  let O:=Vt∩⋂i,error i⁻¹' Iio tol
  have eq:O=⋂i,Vt∩error i⁻¹' Iio tol:=by
    ext x
    simp only [O,mem_inter_iff,mem_iInter]
    exact ⟨fun h i=>⟨h.1,h.2 i⟩,fun h=>⟨(h (.inl 0)).1,fun i=>(h i).2⟩⟩
  have Oo:IsOpen O:=by
    rw [eq]
    exact isOpen_iInter_of_finite (fun i=>((ec i).mono inter_subset_left).isOpen_inter_preimage Vto isOpen_Iio)
  let l (p:T×ℝ):E:=(M p.1,M p.1,p.2)
  have lc:ContinuousOn l (S×ˢ Icc (0:ℝ) 1):=
    (MC.comp continuous_fst.continuousOn (fun _ h=>h.1)).prodMk
      ((MC.comp continuous_fst.continuousOn (fun _ h=>h.1)).prodMk continuous_snd.continuousOn)
  have pgood(s:T)(hs:s∈S):good (M s):=by
    refine ⟨MD s hs,?_⟩
    rw [actualFilling_adapted_spatial_det_same_pressure _ (isUnit_iff_ne_zero.mpr (MD s hs).ne)]
    exact mul_pos_of_neg_of_neg (MT s hs) (MD s hs)
  have fixes(s:T)(hs:s∈S)(χ:ℝ):F (l (s,χ))=M s:=by
    obtain ⟨L,a⟩:=ML s hs
    exact c30rTod5_the_actual_native_end_cutoff_fixes_its_model_for_every_weight (M s) χ
      (isUnit_iff_ne_zero.mpr (MD s hs).ne) (MS s hs) (MT s hs) L a
  have center:l '' (S×ˢ Icc (0:ℝ) 1)⊆O:=by
    rintro _ ⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩
    change (l (s,t)∈Vt) ∧ _
    refine ⟨⟨⟨⟨pgood s hs,pgood s hs⟩,?_⟩,?_⟩,?_⟩
    · change (F (l (s,t))).det<0
      rw [fixes s hs]
      exact MD s hs
    · change ((F (l (s,t)))⁻¹) 0 0<0
      rw [fixes s hs]
      exact MT s hs
    · apply mem_iInter.mpr
      intro a
      cases a <;> simp [error,fixes s hs,N,l,tp]
  obtain ⟨ε,ep,claim⟩:=((SC.prod isCompact_Icc).image_of_continuousOn lc).exists_thickening_subset_open Oo center
  refine ⟨ε,ep,?_⟩
  intro s hs g t ht near f
  let z:E:=(g,M s,t)
  have Dz:dist z (l (s,t))<ε:=by
    change dist (g,M s,t) (M s,M s,t)<ε
    simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using near
  have cs:(s,t)∈S×ˢ Icc (0:ℝ) 1:=⟨hs,ht⟩
  have inside:l (s,t)∈l '' (S×ˢ Icc (0:ℝ) 1):=mem_image_of_mem l cs
  have zo:z∈O:=claim (ball_subset_thickening inside ε (mem_ball.mpr Dz))
  have gz:good g:=zo.1.1.1.1
  have fz:f.det<0:=zo.1.1.2
  have ft:(f⁻¹) 0 0<0:=zo.1.2
  let B:=c30rTod5ActualTimeSpatialBlock
      (-c30rTod5NativeTemporalEndpointMixedSquaredLapse g (M s) t)
      (c30rTod5NativeTemporalEndpointMixedGram g (M s) t)
  have Bu:IsUnit B.det:=by
    apply isUnit_iff_ne_zero.mpr
    intro h
    change (actualFillingADMShiftMatrix B (c30rTod5NativeTemporalEndpointMixedShift g (M s) t) 1).det<0 at fz
    unfold actualFillingADMShiftMatrix actualRankMetric at fz
    rw [one_smul,Matrix.det_mul,Matrix.det_mul,h,mul_zero,zero_mul] at fz
    exact (lt_irrefl (0:ℝ)) fz
  have m:=c30rTod5_the_actual_flat_outer_interpolation_contracts_every_original_mixed_inverse_time_column
    g (M s) t ht (temp g gz) (MT s hs) (MF s hs) Bu
  have err(a:Fin 1⊕(Ix4×Ix4)):error a z<tol:=mem_iInter.mp zo.2 a
  exact ⟨gz.1,temp g gz,fz,ft,err (.inl 0),fun i j=>err (.inr (i,j)),fun i=>(m.2.2 i).2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_compact_family_of_true_temporal_flat_models_pays_a_uniform_native_det_and_inverse_tolerance_and_contracts_the_actual_mix
