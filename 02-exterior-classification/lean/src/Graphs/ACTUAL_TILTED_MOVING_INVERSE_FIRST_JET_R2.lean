import TOD4_GRAPH_ACTUAL_TILTED_COMMON_STATIONARY_INVERSE_WINDOW
import DOC_ACTUAL_CUT_WRITTEN_LOCAL_INVERSE

/-! Differentiate the true inverse used in the common
stationary window, even when each approximating patch was
first constructed in nonstationary observer coordinates. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap Metric
open scoped Topology ContDiff
noncomputable section

theorem actualGraph_same_chosen_stationary_inverse_reads_true_derivative
    (I : OpenPartialHomeomorph SpaceModel SpaceModel) (F : SpaceModel→SpaceModel)
    (y : SpaceModel) (Y : y∈I.target) (eq : ∀ x∈I.source,I x=F x)
    (J : SpaceModel≃L[ℝ]SpaceModel)
    (D : HasFDerivAt F J.toContinuousLinearMap (I.symm y))
    (C : ContDiffAt ℝ ∞ F (I.symm y)) :
    HasFDerivAt I.symm J.symm.toContinuousLinearMap y := by
  let x := I.symm y
  let K := C.toOpenPartialHomeomorph F D (by simp)
  have xy : F x=y := (eq x (I.map_target Y)).symm.trans (I.right_inv Y)
  have X : x∈K.source := C.mem_toOpenPartialHomeomorph_source D (by simp)
  have Y' : y∈K.target := xy ▸ C.image_mem_toOpenPartialHomeomorph_target D (by simp)
  have L : ContDiffAt ℝ ∞ K.symm y := xy ▸ C.to_localInverse D (by simp)
  have E : I.symm=ᶠ[𝓝 y]K.symm := by
    have cont : ContinuousAt I.symm y := I.symm.continuousOn.continuousAt (I.open_target.mem_nhds Y)
    filter_upwards [I.open_target.eventually_mem Y,cont.eventually (K.open_source.eventually_mem X)] with z Z H
    have W : K (I.symm z)=z := (eq _ (I.map_target Z)).symm.trans (I.right_inv Z)
    exact (K.left_inv H).symm.trans (congrArg K.symm W)
  have Kx : K.symm y=x := E.self_of_nhds.symm
  have D' : HasFDerivAt F J.toContinuousLinearMap (K.symm y) := by
    rw [Kx]
    exact D
  have C' : HasFDerivAt (F∘K.symm)
      (J.toContinuousLinearMap.comp (fderiv ℝ K.symm y)) y :=
    D'.comp y (L.differentiableAt (by simp)).hasFDerivAt
  have const : (F∘K.symm)=ᶠ[𝓝 y]id :=
    (K.open_target.eventually_mem Y').mono (fun z Z=>K.right_inv Z)
  have dd : J.toContinuousLinearMap.comp (fderiv ℝ K.symm y)=ContinuousLinearMap.id ℝ SpaceModel := by
    rw [←C'.fderiv,const.fderiv_eq,(hasFDerivAt_id y).fderiv]
  have j' : fderiv ℝ K.symm y=J.symm.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    have a := congrArg (fun B : SpaceModel→L[ℝ]SpaceModel=>J.symm (B v)) dd
    change J.symm (J (fderiv ℝ K.symm y v))=J.symm v at a
    rwa [J.symm_apply_apply] at a
  exact (j' ▸ (L.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq E

theorem actualGraph_moving_inverse_first_jet_difference
    (J K : SpaceModel≃L[ℝ]SpaceModel) :
    J.symm.toContinuousLinearMap-K.symm.toContinuousLinearMap=
      J.symm.toContinuousLinearMap.comp
        ((K.toContinuousLinearMap-J.toContinuousLinearMap).comp K.symm.toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  intro v
  change J.symm v-K.symm v=J.symm (K (K.symm v)-J (K.symm v))
  rw [map_sub,K.apply_symm_apply,J.symm_apply_apply]

theorem actualGraph_uniform_moving_inverse_first_jet_tends_to_same_inverse
    (J : ℕ→SpaceModel≃L[ℝ]SpaceModel) (K : SpaceModel≃L[ℝ]SpaceModel)
    (C : ℝ) (C₀ : 0≤C) (price : ∀ᶠ n in atTop,‖(J n).symm.toContinuousLinearMap‖≤C)
    (H : Tendsto (fun n=>(J n).toContinuousLinearMap) atTop (𝓝 K.toContinuousLinearMap)) :
    Tendsto (fun n=>(J n).symm.toContinuousLinearMap) atTop (𝓝 K.symm.toContinuousLinearMap) := by
  have small : Tendsto (fun n=>C*(‖K.toContinuousLinearMap - (J n).toContinuousLinearMap‖*
      ‖K.symm.toContinuousLinearMap‖)) atTop (𝓝 0) := by
    have e := (tendsto_const_nhds (x:=K.toContinuousLinearMap)).sub H
    have k := (e.norm.mul_const ‖K.symm.toContinuousLinearMap‖).const_mul C
    simpa only [sub_self,norm_zero,zero_mul,mul_zero] using k
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ small
  filter_upwards [price] with n N
  rw [actualGraph_moving_inverse_first_jet_difference (J n) K]
  calc
    _≤‖(J n).symm.toContinuousLinearMap‖*
      ‖(K.toContinuousLinearMap-(J n).toContinuousLinearMap).comp K.symm.toContinuousLinearMap‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _≤C*(‖K.toContinuousLinearMap-(J n).toContinuousLinearMap‖*‖K.symm.toContinuousLinearMap‖) :=
      mul_le_mul N (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) C₀

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_chosen_stationary_inverse_reads_true_derivative
#print axioms EMClassification.Tod4.actualGraph_moving_inverse_first_jet_difference
#print axioms EMClassification.Tod4.actualGraph_uniform_moving_inverse_first_jet_tends_to_same_inverse
