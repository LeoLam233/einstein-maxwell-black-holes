import DOC_ACTUAL_NO_RETURN_NONZERO_R2
import CHRONOLOGY_PHYSICAL_CHART_BRIDGE_R4
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Abel

namespace EMClassification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The real ranked derivative used for a flowbox. The chart pivot ℓ
is nonzero on the actual written generator w; the inverse uses that
same component and no supplementary geometric datum. -/
noncomputable def actualFlowboxPivot
    (ℓ : E →L[ℝ] ℝ) (w : E) (hw : ℓ w ≠ 0) :
    (ℝ × ℓ.ker) ≃L[ℝ] E := by
  let q := fun x : E => ℓ x / ℓ w
  let N : E → ℓ.ker := fun x => ⟨x-q x • w,by
    change ℓ (x-q x • w)=0
    rw [map_sub,map_smul,smul_eq_mul]
    change ℓ x-(ℓ x / ℓ w)*ℓ w=0
    rw [div_mul_cancel₀ (ℓ x) hw,sub_self]⟩
  have hq : Continuous q := ℓ.continuous.div_const _
  have hN : Continuous N := by
    apply Continuous.subtype_mk
    exact continuous_id.sub (hq.smul continuous_const)
  refine
    { toFun := fun p => p.1 • w+p.2.val
      invFun := fun x => (q x,N x)
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_
      map_smul' := ?_
      continuous_toFun := (continuous_fst.smul continuous_const).add
        (continuous_subtype_val.comp continuous_snd)
      continuous_invFun := hq.prodMk hN }
  · rintro ⟨a,u⟩ ⟨b,v⟩
    change (a+b) • w+(u.val+v.val)=(a • w+u.val)+(b • w+v.val)
    rw [add_smul]
    abel
  · rintro a ⟨t,u⟩
    change (a*t) • w+a • u.val=a • (t • w+u.val)
    rw [smul_add,smul_smul]
  · rintro ⟨a,u⟩
    have hu : ℓ u.val=0 := u.property
    have h : q (a • w+u.val)=a := by
      change ℓ (a • w+u.val) / ℓ w=a
      rw [map_add,map_smul,smul_eq_mul,hu,add_zero,mul_div_cancel_right₀ a hw]
    apply Prod.ext h
    apply Subtype.ext
    change (a • w+u.val)-q (a • w+u.val) • w=u.val
    rw [h]
    abel
  · intro x
    change q x • w+(x-q x • w)=x
    abel

end EMClassification

open scoped Manifold

namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

noncomputable def ClassificationInput.actualFlowboxChartVelocity
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) : SpaceTimeModel :=
  mfderiv STModel 𝓘(ℝ,SpaceTimeModel) (extChartAt STModel x.val) x.val (H.T x.val)

theorem ClassificationInput.actualFlowboxChartVelocity_ne_zero
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) :
    H.actualFlowboxChartVelocity x ≠ 0 := by
  intro hz
  have hr := physicalTangent_chart_right_inverse_at_source x.val x.val
    (mem_extChartAt_source x.val) (H.T x.val)
  change mfderiv 𝓘(ℝ,SpaceTimeModel) STModel (extChartAt STModel x.val).symm
    (extChartAt STModel x.val x.val) (H.actualFlowboxChartVelocity x) = H.T x.val at hr
  let e := extChartAt STModel x.val
  let L : TangentSpace 𝓘(ℝ, SpaceTimeModel) (e x.val) →L[ℝ] TVec x.val :=
    mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm (e x.val)
  have hz' : (show TangentSpace 𝓘(ℝ, SpaceTimeModel) (e x.val) from
      H.actualFlowboxChartVelocity x) = 0 := hz
  have hL : L (H.actualFlowboxChartVelocity x) = H.T x.val := hr
  exact H.actualStationaryGenerator_nonzero x
    (hL.symm.trans ((congrArg (fun u : TangentSpace 𝓘(ℝ, SpaceTimeModel) (e x.val) => L u) hz').trans L.map_zero))

noncomputable def actualFlowboxCoordinate (i : Fin 4) : SpaceTimeModel →L[ℝ] ℝ :=
  (show SpaceTimeModel →ₗ[ℝ] ℝ from
    { toFun := fun a => a i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

theorem ClassificationInput.actualFlowboxCoordinate_exists
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) :
    ∃ i : Fin 4, actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0 := by
  classical
  by_contra hn
  apply H.actualFlowboxChartVelocity_ne_zero x
  ext i
  change H.actualFlowboxChartVelocity x i = 0
  by_contra hni
  exact hn ⟨i,hni⟩

noncomputable def ClassificationInput.actualFlowboxChartPivot
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) (i : Fin 4)
    (hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0) :
    (ℝ × (actualFlowboxCoordinate i).ker) ≃L[ℝ] SpaceTimeModel :=
  actualFlowboxPivot (actualFlowboxCoordinate i) (H.actualFlowboxChartVelocity x) hi

end EMClassification

#print axioms EMClassification.actualFlowboxPivot
#print axioms EMClassification.ClassificationInput.actualFlowboxChartVelocity
#print axioms EMClassification.ClassificationInput.actualFlowboxChartVelocity_ne_zero
#print axioms EMClassification.actualFlowboxCoordinate
#print axioms EMClassification.ClassificationInput.actualFlowboxCoordinate_exists
#print axioms EMClassification.ClassificationInput.actualFlowboxChartPivot
