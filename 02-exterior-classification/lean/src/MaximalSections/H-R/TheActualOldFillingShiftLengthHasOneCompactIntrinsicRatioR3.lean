import C30RTod5TheOriginalFillingADMPathFieldsComeFromItsOwnCenteredPhysicalMetricR4
import C30RTod5JointPhysicalADMAtlas

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology ContDiff BigOperators Manifold
noncomputable section

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]
  [CompactSpace B] [Nonempty B]

private theorem c30rTod5_stationary_spatial_block_keeps_the_actual_time_time_slot
    (A : Matrix Ix3 Ix3 ℝ) (H : Matrix Ix4 Ix4 ℝ) :
    ((actualFillingStationaryBlock A).transpose*H*actualFillingStationaryBlock A) 0 0=H 0 0 := by
  let C := actualFillingStationaryBlock A
  have T : C 0 0=1 := rfl
  have V (i : Ix3) : C i.succ 0=0 := rfl
  change ((C.transpose*H)*C) 0 0=H 0 0
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  simp only [T,V,mul_zero,mul_one,Finset.sum_const_zero,add_zero]
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  simp only [Matrix.transpose_apply,T,V,one_mul,zero_mul,Finset.sum_const_zero,add_zero]

private theorem c30rTod5_true_Killing_time_column_pair_is_its_matrix_time_slot
    (G : Cov2) (x : SpaceTimeModel) :
    chartB G x (actualAxisRepack.symm ((1:ℝ),(0:SpaceModel)))
      (actualAxisRepack.symm ((1:ℝ),(0:SpaceModel)))=G x 0 0 := by
  have T : actualAxisRepack.symm ((1:ℝ),(0:SpaceModel))=eAxis 0 := by
    ext i
    obtain ⟨a,b⟩ := c30rLead14_actualAxisRepack_symm_reads_all_slots ((1:ℝ),(0:SpaceModel))
    cases i using Fin.cases with
    | zero => rw [a]; rfl
    | succ i => rw [b]; rfl
  rw [T]
  simp [chartB_eval,eAxis,Fin.sum_univ_succ]

/-- The ratio of physical shift length to squared lapse is an
actual continuous scalar in the same filled metric, since it
is exactly one minus the ratio of the original and static
Killing slots. Compactness of the genuine filling therefore
pays the sole size bound in the two-way path estimate. -/
theorem c30rTod5_the_same_filled_ADM_pair_pays_its_one_finite_intrinsic_shift_size_for_the_actual_path_bound
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (Lor : ∀ t p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt t p (actualFillingNativeADMRead p y)) a b=
        graphMinkowskiPair (J a) (J b))
    (time : ∀ p y,y∈(A.chart p).target→((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) 0 0<0)
    (cross : ∀ p y,y∈(A.chart p).target→∀ i : Ix3,
      ((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) i.succ 0=0) :
    let a := c30rTod5ActualIntrinsicOldADMLapse A D
    let h := c30rTod5ActualIntrinsicOldADMSpatialMetric A D
    let Z := c30rTod5ActualIntrinsicOldADMShift A D
    ∃ s≥0,∀ p,h p (Z p) (Z p)≤s^2*(a p)^2 := by
  intro a h Z
  let g := fun (t : ℝ) (p : B) (y : SpaceModel)=>D.metricAt t p (actualFillingNativeADMRead p y)
  let R := fun (t : ℝ) (p : B)=>g t p (A.chart p p) 0 0
  let f := fun p=>1-R 1 p/R 0 p
  obtain ⟨AP,HP,phys⟩ := c30rTod5_the_same_true_filling_produces_its_actual_intrinsic_ADM_path_fields_and_exact_graph_pair
    A D he hq (Lor 0) time cross
  have mid (t : ℝ) (p x : B) (X : x∈(A.chart p).source) : R t x=g t p (A.chart p x) 0 0 := by
    let J := actualSpatialJacobian (A.transition x p) (A.chart x x)
    let C := actualFillingStationaryBlock J
    have E : g t x (A.chart x x)=C.transpose*(g t p (A.chart p x))*C :=
      D.same_metric_overlap t x p x ⟨A.memSource x,X⟩
    change g t x (A.chart x x) 0 0=_
    rw [E]
    exact c30rTod5_stationary_spatial_block_keeps_the_actual_time_time_slot J _
  have g0 (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) : g 0 p y 0 0<0 := by
    obtain ⟨D0,_⟩ := actualFilling_native_ADM_metric_same_negative_and_symmetric D 0 p y Y
    have S : (g 0 p y).transpose=g 0 p y := by
      change (D.metricAt 0 p (actualFillingNativeADMRead p y)).transpose=
        D.metricAt 0 p (actualFillingNativeADMRead p y)
      rw [actualFilling_native_ADM_metric_reads_same_spatial_slot]
      unfold actualFillingADMShiftMatrix actualRankMetric
      simp only [one_smul,Matrix.transpose_mul,Matrix.transpose_transpose,D.symmetric p y Y,Matrix.mul_assoc]
    exact (c30rTod5_the_same_static_inverse_column_pays_its_covariant_time_and_zero_cross_slots
      (g 0 p y) (isUnit_iff_ne_zero.mpr D0.ne) S (time p y Y) (cross p y Y)).1
  have gC (t : ℝ) (p : B) :
      ContinuousOn (fun y=>g t p y 0 0) (A.chart p).target := by
    obtain ⟨_,GS,_,_,_⟩ := c30rLead14_entire_same_real_ADM_family_has_its_joint_physical_rooms A D Lor p
    have F : ContDiff ℝ ∞ (fun y : SpaceModel=>(t,actualFillingNativeADMRead p y)) :=
      contDiff_const.prodMk (actualAxisRepack.symm.contDiff.comp (contDiff_const.prodMk contDiff_id))
    exact ((GS 0 0).comp F.contDiffOn (fun y Y=>by
      change (actualAxisRepack (actualFillingNativeADMRead p y)).2∈(A.chart p).target
      simpa only [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply] using Y)).continuousOn
  have fC : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro p
    let e := A.chart p
    let a := fun y =>(1:ℝ)-g 1 p y 0 0/(g 0 p y 0 0)
    have Q : ContinuousOn a e.target :=
      continuousOn_const.sub ((gC 1 p).div (gC 0 p) (fun y Y=>(g0 p y Y).ne))
    have h : ContinuousOn (a∘e) e.source :=
      Q.comp e.continuousOn (fun x X=>e.map_source X)
    have V : f=ᶠ[𝓝 p]a∘e := (e.open_source.eventually_mem (A.memSource p)).mono (fun x X=>by
      change 1-R 1 x/R 0 x=1-g 1 p (e x) 0 0/(g 0 p (e x) 0 0)
      rw [mid 1 p x X,mid 0 p x X])
    have q := (h.continuousAt (e.open_source.mem_nhds (A.memSource p))).tendsto.congr' V.symm
    rw [←V.eq_of_nhds] at q
    exact q
  have apsq (p : B) : (a p)^2= -R 0 p := by
    have E : filledADMShiftPair (a p) (h p) (Z p) 0 (1,0) (1,0)=R 0 p := by
      rw [phys]
      simp only [map_zero,c30rTod5_true_Killing_time_column_pair_is_its_matrix_time_slot] <;> rfl
    change -(a p^2*(1:ℝ)*1)+h p (0+(0*1) • Z p) (0+(0*1) • Z p)=R 0 p at E
    simp only [mul_one,zero_mul,zero_smul,add_zero,map_zero,_root_.zero_apply] at E
    linarith only [E]
  have use (p : B) : h p (Z p) (Z p)= f p*(a p)^2 := by
    have E : filledADMShiftPair (a p) (h p) (Z p) 1 (1,0) (1,0)=R 1 p := by
      rw [phys]
      simp only [map_zero,c30rTod5_true_Killing_time_column_pair_is_its_matrix_time_slot] <;> rfl
    change -(a p^2*(1:ℝ)*1)+h p (0+(1*1) • Z p) (0+(1*1) • Z p)=R 1 p at E
    simp only [mul_one,one_smul,zero_add] at E
    have nz : R 0 p≠0 := (g0 p _ ((A.chart p).map_source (A.memSource p))).ne
    rw [apsq] at E ⊢
    change h p (Z p) (Z p)=(1-R 1 p/R 0 p)*(-R 0 p)
    have Q : (1-R 1 p/R 0 p)*(-R 0 p)=R 1 p-R 0 p := by field_simp; ring
    rw [Q]
    linarith only [E]
  obtain ⟨p,_,M⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set B).Nonempty) fC.continuousOn
  let s := Real.sqrt (max 0 (f p))
  refine ⟨s,Real.sqrt_nonneg _,fun q=>?_⟩
  have s2 : s^2=max 0 (f p) := Real.sq_sqrt (le_max_left _ _)
  rw [use,s2]
  exact mul_le_mul_of_nonneg_right ((M (mem_univ q)).trans (le_max_right _ _)) (sq_nonneg _)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_filled_ADM_pair_pays_its_one_finite_intrinsic_shift_size_for_the_actual_path_bound
