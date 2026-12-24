import integration_tod3.RecoveryActualOriginalHarmonicProductChartReadsItsTrueStationaryAndSpaceJets
import C30RTod5TheSameOriginalHarmonicADMEndKeepsItsLiteralCartesianWriterAndItsSmoothLogPolarCollarR2
import C30RTod5TheActualEuclideanLogRadiusOfTheMarkedHarmonicTubeHasItsUniformPhysicalTimeIndependentCovectorR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.Recovery Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {θ:ℝ}

def c30rTod5OriginalADMAffineClock (D:RestActualOriginalPhysicalEndReceipt H θ) : M→ℝ :=
  actualRecoveryExtendDOC H 0 (fun p=>(D.product.symm p).1)

def c30rTod5OriginalADMLogDepth (D:RestActualOriginalPhysicalEndReceipt H θ)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) : M→ℝ :=
  actualRecoveryExtendDOC H 0 (fun p=>Real.log ‖e (D.product.symm p).2‖)

theorem c30rTod5_the_actual_original_ADM_product_clock_is_affine_and_zero_on_its_own_chosen_cut
    (D:RestActualOriginalPhysicalEndReceipt H θ) :
    (∀ q,c30rTod5OriginalADMAffineClock D (D.product (0,q)).val=0) ∧
    ∀ (p:H.actualOutsideOpen) s,
       c30rTod5OriginalADMAffineClock D (H.flow.eval s p.val)=s+c30rTod5OriginalADMAffineClock D p.val := by
  refine ⟨fun q=>?_,fun p s=>?_⟩
  · unfold c30rTod5OriginalADMAffineClock
    rw [actual_recovery_extended_DOC_read_on_its_physical_source,D.product.symm_apply_apply]
  · let w:=D.product.symm p
    let p':=D.product (s+w.1,w.2)
    have p'val : p'.val=H.flow.eval s p.val := by
      change (D.product (s+w.1,w.2)).val=H.flow.eval s p.val
      rw [D.flow,H.flow.add,←D.flow,Prod.mk.eta]
      exact congrArg (H.flow.eval s ∘ Subtype.val) (D.product.apply_symm_apply p)
    rw [←p'val]
    unfold c30rTod5OriginalADMAffineClock
    rw [actual_recovery_extended_DOC_read_on_its_physical_source,
      actual_recovery_extended_DOC_read_on_its_physical_source]
    exact congrArg Prod.fst (D.product.symm_apply_apply (s+w.1,w.2))

/-- Physical smoothness, invertibility and the two differential prices
are all read from the same original harmonic stationary product. The
time derivative is the original normalization, and the radial
covector is that of the actual harmonic Euclidean radius. -/
theorem c30rTod5_the_real_harmonic_ADM_tube_supplies_its_own_invertible_frame_and_unchanged_original_clock_and_log_covectors
    (D:RestActualOriginalPhysicalEndReceipt H θ)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (z:SpaceTimeModel) (ez:restActualGraphProjection z∈e.target)
    (nonzero:restActualGraphProjection z≠0) :
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    ContMDiffOn CutModel CutModel ∞ e e.source→ContMDiffOn CutModel CutModel ∞ e.symm e.target→
    let Y:=fun w:SpaceTimeModel=>(restMassActualProductChartRead D.product e D.a⁻¹ w).val
    let p:=Y z
    let J:=mfderiv STModel STModel Y z
    let L:=J.comp actualAxisRepack.symm.toContinuousLinearMap
    let t:=c30rTod5OriginalADMAffineClock D
    let ℓ:=c30rTod5OriginalADMLogDepth D e
    ContMDiffAt STModel STModel ∞ Y z ∧ Bijective J ∧
    ContMDiffAt STModel RModel ∞ t p ∧ ContMDiffAt STModel RModel ∞ ℓ p ∧
    (∀ w:ℝ×SpaceModel,(mfderiv STModel RModel t p) (L w)=D.a⁻¹*w.1) ∧
    ‖(show SpaceTimeModel→L[ℝ]ℝ from mfderiv STModel RModel ℓ p).comp L‖≤‖restActualGraphProjection z‖⁻¹ ∧
    L (1,0)=D.a⁻¹ • H.T p := by
  intro es ei Y p J L t ℓ
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let Ns:=H.actualOutsideOpen
  let X:=restActualGraphProjection ⁻¹' e.target
  have Xo : IsOpen X:=e.open_target.preimage restActualGraphProjection.continuous
  let Z:=restMassActualProductChartRead D.product e D.a⁻¹ z
  let R:=restMassActualProductChartWrite D.product e D.a⁻¹
  let A:=actualRecoveryExtendDOC H (0:SpaceTimeModel) R
  have yc : ContMDiffOn STModel STModel ∞ Y X :=
    (contMDiff_subtype_val (I:=STModel) (U:=Ns)).comp_contMDiffOn
      (rest_mass_actual_product_chart_read_smooth D.product e D.a⁻¹ D.productSmooth ei)
  have YS : ContMDiffAt STModel STModel ∞ Y z := yc.contMDiffAt (Xo.mem_nhds ez)
  have src : (D.product.symm Z).2∈e.source := by
    change (D.product.symm (D.product (D.a⁻¹*z 0,e.symm (restActualGraphProjection z)))).2∈e.source
    rw [D.product.symm_apply_apply]
    exact e.map_target ez
  have invSmooth : ContMDiffAt STModel STModel ∞ R Z :=
    (rest_mass_actual_product_chart_write_smooth D.product e D.a⁻¹ D.productInverseSmooth es).contMDiffAt
      ((e.open_source.preimage (continuous_snd.comp D.productInverseSmooth.continuous)).mem_nhds src)
  have amb : ContMDiffAt STModel STModel ∞ A p := by
    change ContMDiffAt STModel STModel ∞ A Z.val
    apply (contMDiffAt_subtype_iff (I:=STModel) (I':=STModel) (U:=Ns) (f:=A)).mp
    exact invSmooth.congr_of_eventuallyEq (Eventually.of_forall (actual_recovery_extended_DOC_read_on_its_physical_source H _ _))
  have near : A∘Y=ᶠ[𝓝 z](id:SpaceTimeModel→SpaceTimeModel) := by
    filter_upwards [Xo.mem_nhds ez] with w W
    change A (restMassActualProductChartRead D.product e D.a⁻¹ w).val=w
    unfold A
    rw [actual_recovery_extended_DOC_read_on_its_physical_source]
    exact rest_mass_actual_product_chart_read_write_exact D.product e D.a⁻¹ (inv_ne_zero D.a0.ne') w W
  have inv : LeftInverse (mfderiv STModel STModel A p) J := by
    intro w
    have h := near.mfderiv_eq (I:=STModel) (I':=STModel)
    rw [mfderiv_id] at h
    have e := mfderiv_comp_apply z (amb.mdifferentiableAt (by simp)) (YS.mdifferentiableAt (by simp)) w
    exact e.symm.trans (DFunLike.congr_fun h w)
  have bij : Bijective J := ⟨inv.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=J.toLinearMap) rfl).mp inv.injective⟩
  have tS : ContMDiffAt STModel RModel ∞ t p := by
    change ContMDiffAt STModel RModel ∞ t Z.val
    apply (contMDiffAt_subtype_iff (I:=STModel) (I':=RModel) (U:=Ns) (f:=t)).mp
    have h:= (contMDiff_fst.comp D.productInverseSmooth).contMDiffAt (x:=Z)
    exact h.congr_of_eventuallyEq (Eventually.of_forall (actual_recovery_extended_DOC_read_on_its_physical_source H _ _))
  let normLog:SpaceModel→ℝ:=fun x=>Real.log ‖x‖
  have eq : e (D.product.symm Z).2=restActualGraphProjection z := by
    change e (D.product.symm (D.product (D.a⁻¹*z 0,e.symm (restActualGraphProjection z)))).2=_
    rw [D.product.symm_apply_apply,e.right_inv ez]
  have ℓS : ContMDiffAt STModel RModel ∞ ℓ p := by
    change ContMDiffAt STModel RModel ∞ ℓ Z.val
    apply (contMDiffAt_subtype_iff (I:=STModel) (I':=RModel) (U:=Ns) (f:=ℓ)).mp
    have coord : ContMDiffAt STModel CutModel ∞ (fun u:Ns=>e (D.product.symm u).2) Z :=
      (es.contMDiffAt (e.open_source.mem_nhds src)).comp Z (contMDiff_snd.comp D.productInverseSmooth).contMDiffAt
    have lg : ContDiffAt ℝ ∞ normLog (e (D.product.symm Z).2) :=
      (contDiffAt_norm ℝ (eq.symm ▸ nonzero)).log (norm_ne_zero_iff.mpr (eq.symm ▸ nonzero))
    have lc : ContMDiffAt STModel RModel ∞ (fun u:Ns=>normLog (e (D.product.symm u).2)) Z :=
      lg.contMDiffAt.comp Z coord
    refine lc.congr_of_eventuallyEq (Eventually.of_forall (fun x=>?_))
    exact actual_recovery_extended_DOC_read_on_its_physical_source H (0:ℝ)
      (fun q:Ns=>Real.log ‖e (D.product.symm q).2‖) x
  let I := actualAxisRepack
  let z' := I z
  let U := Y∘I.symm
  have pU : U z'=p := congrArg Y (I.symm_apply_apply z)
  have im : ContMDiff (𝓘(ℝ,ℝ×SpaceModel)) STModel ∞ I.symm:=I.symm.contDiff.contMDiff
  have us : MDifferentiableAt (𝓘(ℝ,ℝ×SpaceModel)) STModel U z' :=
    ((show ContMDiffAt STModel STModel ∞ Y (I.symm z') from (I.symm_apply_apply z).symm ▸ YS).comp
      z' im.contMDiffAt).mdifferentiableAt (by simp)
  have mI : HasMFDerivAt (𝓘(ℝ,ℝ×SpaceModel)) STModel I.symm z' I.symm.toContinuousLinearMap :=
    hasMFDerivAt_iff_hasFDerivAt.mpr I.symm.toContinuousLinearMap.hasFDerivAt
  have dU : mfderiv (𝓘(ℝ,ℝ×SpaceModel)) STModel U z'=L := by
    have Jy : MDifferentiableAt STModel STModel Y (I.symm z') :=
      (I.symm_apply_apply z).symm ▸ YS.mdifferentiableAt (by simp)
    exact ((Jy.hasMFDerivAt.comp z' mI).mfderiv).trans (by rw [I.symm_apply_apply];rfl)
  have coord w : (I.symm w : SpaceTimeModel) 0=w.1 ∧ restActualGraphProjection (I.symm w)=w.2 := by
    constructor
    · rfl
    · have R : I.symm w=restTimeWrittenSlice w.1 w.2 := by
        apply PiLp.ext
        intro i
        refine Fin.cases ?_ (fun j=>?_) i
        · change w.1=restTimeWrittenSlice w.1 w.2 0
          exact (rest_time_written_slice_reads w.1 w.2 (0:Ix3)).1.symm
        · change w.2 j=restTimeWrittenSlice w.1 w.2 j.succ
          exact (rest_time_written_slice_reads w.1 w.2 j).2.symm
      rw [R,rest_actual_graph_projection_slice]
  have tr : t∘U=fun w:ℝ×SpaceModel=>D.a⁻¹*w.1 := by
    funext w
    change t (restMassActualProductChartRead D.product e D.a⁻¹ (I.symm w)).val=_
    change actualRecoveryExtendDOC H 0 _ (restMassActualProductChartRead D.product e D.a⁻¹ (I.symm w)).val=_
    rw [actual_recovery_extended_DOC_read_on_its_physical_source]
    unfold restMassActualProductChartRead
    rw [D.product.symm_apply_apply]
    exact congrArg (fun v:ℝ=>D.a⁻¹*v) (coord w).1
  have lr : ℓ∘U=ᶠ[𝓝 z'] (fun w:ℝ×SpaceModel=>Real.log ‖w.2‖) := by
    have zz : z'.2=restActualGraphProjection z := by
      have e := (coord z').2
      rwa [I.symm_apply_apply,eq_comm] at e
    have inz : z'.2∈e.target := zz.symm ▸ ez
    filter_upwards [(e.open_target.preimage continuous_snd).mem_nhds (show z'∈Prod.snd ⁻¹' e.target from inz)] with w W
    change w.2∈e.target at W
    change ℓ (restMassActualProductChartRead D.product e D.a⁻¹ (I.symm w)).val=_
    unfold ℓ c30rTod5OriginalADMLogDepth
    rw [actual_recovery_extended_DOC_read_on_its_physical_source]
    unfold restMassActualProductChartRead
    rw [D.product.symm_apply_apply,(coord w).2,e.right_inv W]
  have JCt := ( (show ContMDiffAt STModel RModel ∞ t (U z') from pU.symm ▸ tS).mdifferentiableAt (by simp)
      |>.hasMFDerivAt.comp z' us.hasMFDerivAt).mfderiv
  have JCl := ( (show ContMDiffAt STModel RModel ∞ ℓ (U z') from pU.symm ▸ ℓS).mdifferentiableAt (by simp)
      |>.hasMFDerivAt.comp z' us.hasMFDerivAt).mfderiv
  have cL : (fun w:ℝ×SpaceModel=>D.a⁻¹*w.1)=D.a⁻¹ • ContinuousLinearMap.fst ℝ ℝ SpaceModel := by
    funext w; rfl
  have nt : HasMFDerivAt (𝓘(ℝ,ℝ×SpaceModel)) RModel (t∘U) z'
      (D.a⁻¹ • ContinuousLinearMap.fst ℝ ℝ SpaceModel) := by
    rw [tr,cL]
    exact hasMFDerivAt_iff_hasFDerivAt.mpr (D.a⁻¹ • ContinuousLinearMap.fst ℝ ℝ SpaceModel).hasFDerivAt
  rw [nt.mfderiv,pU,dU] at JCt
  have scalarDeriv : (mfderiv (𝓘(ℝ,ℝ×SpaceModel)) RModel (ℓ∘U) z' :
      (ℝ×SpaceModel)→L[ℝ]ℝ)=fderiv ℝ (fun w:ℝ×SpaceModel=>Real.log ‖w.2‖) z' := by
    rw [mfderiv_eq_fderiv,lr.fderiv_eq]
  have JCl' : (mfderiv (𝓘(ℝ,ℝ×SpaceModel)) RModel (ℓ∘U) z' :
      (ℝ×SpaceModel)→L[ℝ]ℝ)=(show SpaceTimeModel→L[ℝ]ℝ from mfderiv STModel RModel ℓ p).comp L := by
    rw [pU,dU] at JCl
    exact JCl
  rw [scalarDeriv] at JCl'
  have zz : z'.2=restActualGraphProjection z := by
    have e := (coord z').2
    rwa [I.symm_apply_apply,eq_comm] at e
  refine ⟨YS,bij,tS,ℓS,fun w=>?_,?_,?_⟩
  · exact (DFunLike.congr_fun JCt w).symm
  · have P : fderiv ℝ (fun w:ℝ×SpaceModel=>Real.log ‖w.2‖) z' =
        (show SpaceTimeModel→L[ℝ]ℝ from mfderiv STModel RModel ℓ p).comp L := JCl'
    rw [←P,←zz]
    exact (c30rTod5_the_actual_cartesian_log_radius_has_its_constant_time_and_reciprocal_native_covector_bound z' (zz.symm ▸ nonzero)).2.1
  · change J (I.symm (1,0))=_
    have axis : I.symm ((1:ℝ),(0:SpaceModel))=eAxis 0 := by
      apply actualAxisRepack.injective
      exact (I.apply_symm_apply _).trans actual_axisRepack_axis0.symm
    rw [axis]
    exact actual_recovery_native_product_time_axis_is_the_normalized_original_Killing_vector H D e z ez ei

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_original_ADM_product_clock_is_affine_and_zero_on_its_own_chosen_cut
#print axioms EMClassification.Tod4.c30rTod5_the_real_harmonic_ADM_tube_supplies_its_own_invertible_frame_and_unchanged_original_clock_and_log_covectors
