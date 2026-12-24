import C30RTod5ActualAnnularSwitchKeepsTheTrueModelTravelDirectionR2
import C30RTod5TheTrueNonlinearFlatOuterCutoffContractsTheSameOldMixedInverseTimeColumnWithoutAnyNewDecayInputR4

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric
open Tod3.SpinClifford Tod3.StationaryTransform
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 0 in
theorem c30rTod5_uniform_old_cartesian_pressure_slots_and_the_actual_inverse_shift_are_preserved_by_every_true_flat_cutoff_weight
    (M:C30RTod5AnnulusTensor)(md:M.det<0)(ms:M.transpose=M)(mt:(M⁻¹) 0 0<0)
    (mf:∀i:Ix3,(M⁻¹) i.succ 0=0)
    (L:SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (model:∀u v,actualFillingPair4 M u v=graphMinkowskiPair (L u) (L v))
    (tol:ℝ)(tp:0<tol):
    ∃ε>0,∀(G:C30RTod5AnnulusTensor)(χ:ℝ),χ∈Icc (0:ℝ) 1→dist G M<ε→
      let F:=c30rTod5GenuineNativeTemporalCutoff G M χ
      G.det<0 ∧ (G⁻¹) 0 0<0 ∧ F.det<0 ∧ (F⁻¹) 0 0<0 ∧
      |F.det-M.det|<tol ∧ (∀i j,|(F⁻¹) i j-(M⁻¹) i j|<tol) ∧
      (∀i:Ix3,|(F⁻¹) i.succ 0|≤|(G⁻¹) i.succ 0|):=by
  let E:=C30RTod5AnnulusTensor×ℝ
  let G:E→C30RTod5AnnulusTensor:=Prod.fst
  let χ:E→ℝ:=Prod.snd
  let F:E→C30RTod5AnnulusTensor:=fun z=>c30rTod5GenuineNativeTemporalCutoff (G z) M (χ z)
  let gDet:E→ℝ:=fun z=>(G z).det
  let gMin:E→ℝ:=fun z=>(actualFillingAdaptedSpatialMetric (G z)).det
  have gD:Continuous gDet:=by unfold gDet G;fun_prop
  have gC:Continuous gMin:=by unfold gMin G actualFillingAdaptedSpatialMetric;fun_prop
  let U: Set E:=gDet⁻¹' Iio (0:ℝ) ∩ gMin⁻¹' Ioi (0:ℝ)
  have Uo:IsOpen U:=(isOpen_Iio.preimage gD).inter (isOpen_Ioi.preimage gC)
  have GT(z:E)(zu:z∈U):((G z)⁻¹) 0 0<0:=by
    have h:0<(actualFillingAdaptedSpatialMetric (G z)).det:=zu.2
    have n:(G z).det<0:=zu.1
    rw [actualFilling_adapted_spatial_det_same_pressure _ (isUnit_iff_ne_zero.mpr n.ne)] at h
    by_contra! H
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos H n.le)) h
  let entry(i j:Ix4):C30RTod5AnnulusTensor→L[ℝ]ℝ:=
    (ContinuousLinearMap.proj j:(Ix4→ℝ)→L[ℝ]ℝ).comp (ContinuousLinearMap.proj i)
  have gS(i j:Ix4):ContDiffOn ℝ ∞ (fun z:E=>G z i j) U:=
    ((entry i j).contDiff.comp contDiff_fst).contDiffOn
  have fS(i j:Ix4):ContDiffOn ℝ ∞ (fun z:E=>F z i j) U:=
    c30rTod5_the_same_true_end_switch_is_smooth_in_all_parameters_and_all_written_columns
      U G (fun _=>M) χ contDiff_snd.contDiffOn gS (fun _ _=>contDiffOn_const)
      (fun z h=>(show (G z).det<0 from h.1).ne) (fun _ _=>md.ne) GT (fun _ _=>mt) i j
  have FC:ContinuousOn F U:=by
    change ContinuousOn (fun (z:E) (i j:Ix4)=>F z i j) U
    exact continuousOn_pi.mpr (fun i=>continuousOn_pi.mpr (fun j=>(fS i j).continuousOn))
  have detC:ContinuousOn (fun z:E=>(F z).det) U:=(by fun_prop : Continuous (fun z:C30RTod5AnnulusTensor=>z.det)).comp_continuousOn FC
  let V:=U∩(fun z:E=>(F z).det)⁻¹' Iio (0:ℝ)
  have Vo:IsOpen V:=detC.isOpen_inter_preimage Uo isOpen_Iio
  have invC(i j:Ix4):ContinuousOn (fun z:E=>(F z)⁻¹ i j) V:=
    (actualMatrix_inverse_coefficient_contDiffOn V F
      (fun i j=>(fS i j).mono inter_subset_left) (fun z h=>(show (F z).det<0 from h.2).ne) i j).continuousOn
  let T:Fin 1⊕(Ix4×Ix4)→E→ℝ :=
    Sum.elim (fun _ z=>|(F z).det-M.det|) (fun p z=>|(F z)⁻¹ p.1 p.2-(M⁻¹) p.1 p.2|)
  have TC(p:Fin 1⊕(Ix4×Ix4)):ContinuousOn (T p) V:=by
    cases p with
    | inl x=>exact continuous_abs.comp_continuousOn (((detC.mono inter_subset_left)).sub continuousOn_const)
    | inr p=>exact continuous_abs.comp_continuousOn ((invC p.1 p.2).sub continuousOn_const)
  let O:=V ∩ (fun z=>(F z)⁻¹ 0 0)⁻¹' Iio (0:ℝ) ∩ ⋂p,T p⁻¹' Iio tol
  have OV:IsOpen (V∩(fun z=>(F z)⁻¹ 0 0)⁻¹' Iio (0:ℝ)):=
    (invC 0 0).isOpen_inter_preimage Vo isOpen_Iio
  let Vt:=V∩(fun z=>(F z)⁻¹ 0 0)⁻¹' Iio (0:ℝ)
  have Oa:O=⋂p,Vt∩T p⁻¹' Iio tol:=by
    ext x
    simp only [O,Vt,mem_inter_iff,mem_iInter]
    exact ⟨fun h i=>⟨h.1,h.2 i⟩,fun h=>⟨(h (Sum.inl 0)).1,fun i=>(h i).2⟩⟩
  have Oo:IsOpen O:=by
    rw [Oa]
    exact isOpen_iInter_of_finite (fun p=>((TC p).mono inter_subset_left).isOpen_inter_preimage OV isOpen_Iio)
  let C:ℝ→E:=fun t=>(M,t)
  have CC:Continuous C:=continuous_const.prodMk continuous_id
  have mU:∀s:ℝ,C s∈U:=by
    intro s
    have h:0<(actualFillingAdaptedSpatialMetric M).det:=by
      rw [actualFilling_adapted_spatial_det_same_pressure _ (isUnit_iff_ne_zero.mpr md.ne)]
      exact mul_pos_of_neg_of_neg mt md
    exact ⟨md,h⟩
  have fm(s:ℝ):F (C s)=M:=
    c30rTod5_the_actual_native_end_cutoff_fixes_its_model_for_every_weight M s
      (isUnit_iff_ne_zero.mpr md.ne) ms mt L model
  have CO:C '' Icc (0:ℝ) 1⊆O:=by
    rintro _ ⟨s,_,rfl⟩
    refine ⟨⟨⟨mU s,?_⟩,?_⟩,?_⟩
    · change (F (C s)).det<0;rw [fm];exact md
    · change ((F (C s))⁻¹) 0 0<0;rw [fm];exact mt
    · apply mem_iInter.mpr
      intro p
      cases p <;> simp [T,fm,tp]
  obtain ⟨ε,εp,oc⟩:=(isCompact_Icc.image CC).exists_thickening_subset_open Oo CO
  refine ⟨ε,εp,?_⟩
  intro g χ0 hi gclose Factual
  let z:E:=(g,χ0)
  have dZ:dist z (C χ0)<ε:=by
    change dist (g,χ0) (M,χ0)<ε
    rwa [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
  have zo:z∈O:=oc (ball_subset_thickening (mem_image_of_mem C hi) ε (mem_ball.mpr dZ))
  have uo:z∈U:=zo.1.1.1
  have gt:(g⁻¹) 0 0<0:=GT z uo
  have fn:Factual.det<0:=zo.1.1.2
  have ft:(Factual⁻¹) 0 0<0:=zo.1.2
  let A:=c30rTod5ActualTimeSpatialBlock
    (-c30rTod5NativeTemporalEndpointMixedSquaredLapse g M χ0)
    (c30rTod5NativeTemporalEndpointMixedGram g M χ0)
  have Au:IsUnit A.det:=by
    apply isUnit_iff_ne_zero.mpr
    intro hc
    change (actualFillingADMShiftMatrix A (c30rTod5NativeTemporalEndpointMixedShift g M χ0) 1).det<0 at fn
    unfold actualFillingADMShiftMatrix actualRankMetric at fn
    rw [one_smul,Matrix.det_mul,Matrix.det_mul,hc,mul_zero,zero_mul] at fn
    exact (lt_irrefl _ fn)
  have mix:=c30rTod5_the_actual_flat_outer_interpolation_contracts_every_original_mixed_inverse_time_column
    g M χ0 hi gt mt mf Au
  have bnd(p:Fin 1⊕(Ix4×Ix4)):T p z<tol:=mem_iInter.mp zo.2 p
  exact ⟨uo.1,gt,fn,ft,bnd (Sum.inl 0),fun i j=>bnd (Sum.inr (i,j)),
    fun i=>(mix.2.2 i).2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_uniform_old_cartesian_pressure_slots_and_the_actual_inverse_shift_are_preserved_by_every_true_flat_cutoff_weight
