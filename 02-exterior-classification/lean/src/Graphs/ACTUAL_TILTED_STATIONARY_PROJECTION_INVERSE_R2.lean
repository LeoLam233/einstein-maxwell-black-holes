import TOD4_GRAPH_ACTUAL_VERTICAL_SAME_CONORMAL_R6
import DOC_ACTUAL_CUT_WRITTEN_LOCAL_INVERSE

/-! After excluding lapse zero, the actual stationary spatial
projection of an original tilted patch has a smooth inverse.
The inverse comes from its true derivative, not a preselected
global smooth graph over the stationary coordinates. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section

theorem actualGraph_true_tilted_projection_bijective_of_positive_conormal
    (J : (ℝ×SpaceModel)≃L[ℝ](ℝ×SpaceModel)) (U : SpaceModel→L[ℝ]ℝ)
    (trans : 0<(J.symm (1,0)).1-U (J.symm (1,0)).2) :
    Bijective ((ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp
      (J.toContinuousLinearMap.comp (U.prod (ContinuousLinearMap.id ℝ SpaceModel)))) := by
  let B := (ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp
      (J.toContinuousLinearMap.comp (U.prod (ContinuousLinearMap.id ℝ SpaceModel)))
  have zero (v : SpaceModel) (hv : B v=0) : v=0 := by
    let a : ℝ := (J (U v,v)).1
    have V : J (U v,v)=a • ((1,0):ℝ×SpaceModel) := by
      apply Prod.ext
      · change a=a*1
        rw [mul_one]
      · change (J (U v,v)).2=a • (0:SpaceModel)
        rw [smul_zero]
        exact hv
    have W : (U v,v)=a • J.symm (1,0) := by
      have E := congrArg J.symm V
      rw [J.symm_apply_apply,map_smul] at E
      exact E
    let P : (ℝ×SpaceModel)→L[ℝ]ℝ :=
      ContinuousLinearMap.fst ℝ ℝ SpaceModel-U.comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel)
    have A := congrArg P W
    rw [map_smul,smul_eq_mul] at A
    change U v-U v=a*((J.symm (1,0)).1-U (J.symm (1,0)).2) at A
    have az : a=0 := (mul_eq_zero.mp ((sub_self (U v)).symm.trans A).symm).resolve_right trans.ne'
    rw [az,zero_smul] at W
    exact congrArg Prod.snd W
  have inj : Injective B := by
    intro a b E
    apply sub_eq_zero.mp
    apply zero
    rw [map_sub,E,sub_self]
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=B.toLinearMap) rfl).mp inj⟩

theorem actualGraph_same_tilted_patch_stationary_projection_has_true_smooth_inverse
    (p : ℝ×SpaceModel→ℝ×SpaceModel) (u : SpaceModel→ℝ) (x : SpaceModel)
    (J : (ℝ×SpaceModel)≃L[ℝ](ℝ×SpaceModel))
    (pC : ContDiffAt ℝ ∞ p (u x,x)) (uC : ContDiffAt ℝ ∞ u x)
    (D : HasFDerivAt p J.toContinuousLinearMap (u x,x))
    (trans : 0<(J.symm (1,0)).1-(fderiv ℝ u x) (J.symm (1,0)).2) :
    let F := fun y=>(p (u y,y)).2
    ∃ I : OpenPartialHomeomorph SpaceModel SpaceModel,
      x∈I.source ∧ F x∈I.target ∧ (∀ y,I y=F y) ∧ ContDiffAt ℝ ∞ I.symm (F x) := by
  intro F
  let U := fderiv ℝ u x
  let P := ContinuousLinearMap.snd ℝ ℝ SpaceModel
  let B := P.comp (J.toContinuousLinearMap.comp (U.prod (ContinuousLinearMap.id ℝ SpaceModel)))
  let j := fun y=>(u y,y)
  have I : HasFDerivAt j (U.prod (ContinuousLinearMap.id ℝ SpaceModel)) x :=
    (uC.differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_id x)
  change HasFDerivAt p J.toContinuousLinearMap (j x) at D
  change ContDiffAt ℝ ∞ p (j x) at pC
  have K : HasFDerivAt (p∘j) (J.toContinuousLinearMap.comp (U.prod (ContinuousLinearMap.id ℝ SpaceModel))) x :=
    HasFDerivAt.comp (f:=j) (g:=p) x D I
  have E : HasFDerivAt F B x := P.hasFDerivAt.comp (f:=p∘j) x K
  have jC : ContDiffAt ℝ ∞ j x := uC.prodMk contDiffAt_id
  have pJ : ContDiffAt ℝ ∞ (p∘j) x := pC.comp x jC
  have C : ContDiffAt ℝ ∞ F x := P.contDiff.contDiffAt.comp x pJ
  have Bj := actualGraph_true_tilted_projection_bijective_of_positive_conormal J U trans
  let V : SpaceModel≃L[ℝ]SpaceModel :=
    (LinearEquiv.ofBijective B.toLinearMap Bj).toContinuousLinearEquiv
  have vE : HasFDerivAt F V.toContinuousLinearMap x := E
  let W := C.toOpenPartialHomeomorph F vE (by simp)
  exact ⟨W,C.mem_toOpenPartialHomeomorph_source vE (by simp),
    C.image_mem_toOpenPartialHomeomorph_target vE (by simp),fun _=>rfl,C.to_localInverse vE (by simp)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_true_tilted_projection_bijective_of_positive_conormal
#print axioms EMClassification.Tod4.actualGraph_same_tilted_patch_stationary_projection_has_true_smooth_inverse