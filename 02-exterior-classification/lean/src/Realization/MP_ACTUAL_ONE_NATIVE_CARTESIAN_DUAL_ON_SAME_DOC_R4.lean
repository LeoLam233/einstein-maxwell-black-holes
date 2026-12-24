import TOD2_REALIZATION_ACTUAL_CARTESIAN_DUAL_SAME_AMBIENT_CHART_R8
import TOD2_REALIZATION_MP_ACTUAL_PUBLISHED_MODEL_MATCHES_NATIVE_SAME_FIELDS_R9

/-! The one ambient MP dual is read in the same native chart that
recognizes the actual g, F and T, including at any zeros of F. -/
namespace EMClassification.MPCenters
open Set Filter Function Topology TopologicalSpace ConverseGlue Tod4
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation "E" => SpaceTimeModel
variable {k:ℕ}
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem mp_actual_same_original_native_hodge_serves_the_entire_true_DOC
    (P:MPCenters k) (H:ClassificationInput (M:=M) (S:=S))
    (f:P.actualMPExteriorOpen→M) (h:IsOpenEmbedding f) (HD:H.outside=range f)
    (J:P.actualMPExteriorOpen→E≃L[ℝ]E)
    (g:∀x u v,H.g (f x) (J x u) (J x v)=P.actualMPManifoldExteriorMetric x u v)
    (F:∀x u v,H.F (f x) (J x u) (J x v)=P.actualMPManifoldExteriorFaraday x u v)
    (C:ChartDiffeo H.outside (MPregion P))
    (Z:∀x:P.actualMPExteriorOpen,C.toFun (f x)=x.val)
    (D:∀x:P.actualMPExteriorOpen,∀u:E,(mfderiv STModel STModel C.toFun (f x) (J x u):E)=u) :
    let B:=originalNativeCartesianAmbientDual C.toFun P.actualMPFullNativeMetric P.actualMPFullNativeFaraday
    ActualDualOn H.outside H.g H.F B∧
    ∀x:P.actualMPExteriorOpen,∀u v:E,
      B (f x) (J x u) (J x v)=chartB (fun z=>physicalPointDual (P.actualMPFullNativeMetric z)
        (P.actualMPFullNativeFaraday z) 1) x.val u v := by
  intro B
  have O:IsOpen H.outside:=HD.symm ▸ h.isOpen_range
  have DJ (x:P.actualMPExteriorOpen) (v:E):
      (mfderiv STModel STModel C.toFun (f x) v:E)=(J x).symm v:=by
    have R : J x ((J x).symm v)=v:=(J x).apply_symm_apply v
    exact (congrArg (fun u:E=>(mfderiv STModel STModel C.toFun (f x) u:E)) R).symm.trans (D x _)
  have Q (y:M) (Y:y∈H.outside):Bijective (mfderiv STModel STModel C.toFun y):=by
    have Y₀:y∈range f:=HD ▸ Y
    obtain ⟨x,rfl⟩:=Y₀
    have A : (fun v:E=>(mfderiv STModel STModel C.toFun (f x) v:E))=(J x).symm:=funext (DJ x)
    exact (congrArg (fun T:E→E=>Bijective T) A).mpr (J x).symm.bijective
  have det (y:M) (Y:y∈H.outside):(P.actualMPFullNativeMetric (C.toFun y)).det<0:=by
    have Y₀:y∈range f:=HD ▸ Y
    obtain ⟨x,rfl⟩:=Y₀
    rw [Z]
    let H:=P.actualMPFullNativeH x.val
    have hx:0<H:=P.actualMPAmbientH_pos _
    have K : (mpStaticNativeMetric H).det= -(H^2)^2 := by
      simp [mpStaticNativeMetric,Matrix.det_diagonal,Fin.prod_univ_succ]
      field_simp [hx.ne']
    change (mpStaticNativeMetric H).det<0
    rw [K]
    exact neg_lt_zero.mpr (sq_pos_of_pos (sq_pos_of_pos hx))
  have g₀ (x:P.actualMPExteriorOpen) (u v:TVec (f x)) : H.g (f x) u v=
      chartB P.actualMPFullNativeMetric (C.toFun (f x))
        (mfderiv STModel STModel C.toFun (f x) u) (mfderiv STModel STModel C.toFun (f x) v):=by
    have U : J x ((J x).symm (u:E))=(u:E):=(J x).apply_symm_apply u
    have V : J x ((J x).symm (v:E))=(v:E):=(J x).apply_symm_apply v
    have K := (congrArg₂ (fun a b:E=>H.g (f x) a b) U.symm V.symm).trans (g x _ _)
    refine K.trans ?_
    let L:E→L[ℝ]E:=mfderiv STModel STModel C.toFun (f x)
    change chartB P.actualMPFullNativeMetric x.val ((J x).symm u) ((J x).symm v)=
      chartB P.actualMPFullNativeMetric (C.toFun (f x)) (L u) (L v)
    rw [Z]
    exact congrArg₂ (fun a b:E=>chartB P.actualMPFullNativeMetric x.val a b) (DJ x u).symm (DJ x v).symm
  have F₀ (x:P.actualMPExteriorOpen) (u v:TVec (f x)) : H.F (f x) u v=
      chartB P.actualMPFullNativeFaraday (C.toFun (f x))
        (mfderiv STModel STModel C.toFun (f x) u) (mfderiv STModel STModel C.toFun (f x) v):=by
    have U : J x ((J x).symm (u:E))=(u:E):=(J x).apply_symm_apply u
    have V : J x ((J x).symm (v:E))=(v:E):=(J x).apply_symm_apply v
    have K := (congrArg₂ (fun a b:E=>H.F (f x) a b) U.symm V.symm).trans (F x _ _)
    refine K.trans ?_
    let L:E→L[ℝ]E:=mfderiv STModel STModel C.toFun (f x)
    change chartB P.actualMPFullNativeFaraday x.val ((J x).symm u) ((J x).symm v)=
      chartB P.actualMPFullNativeFaraday (C.toFun (f x)) (L u) (L v)
    rw [Z]
    exact congrArg₂ (fun a b:E=>chartB P.actualMPFullNativeFaraday x.val a b) (DJ x u).symm (DJ x v).symm
  refine ⟨original_same_native_cartesian_pullback_recognizes_true_ambient_dual H.outside O C.toFun C.smooth Q
    H.g H.F H.lorentz P.actualMPFullNativeMetric P.actualMPFullNativeFaraday det ?_ ?_,?_⟩
  · intro y Y
    have Y₀:y∈range f:=HD ▸ Y
    obtain ⟨x,rfl⟩:=Y₀
    exact g₀ x
  · intro y Y
    have Y₀:y∈range f:=HD ▸ Y
    obtain ⟨x,rfl⟩:=Y₀
    exact F₀ x
  · intro x u v
    let G:Cov2:=fun z=>physicalPointDual (P.actualMPFullNativeMetric z) (P.actualMPFullNativeFaraday z) 1
    let L:E→L[ℝ]E:=mfderiv STModel STModel C.toFun (f x)
    have h₀ : B (f x) (J x u) (J x v)=chartB G (C.toFun (f x)) (L (J x u)) (L (J x v)):=
      original_native_cartesian_ambient_dual_pair C.toFun P.actualMPFullNativeMetric P.actualMPFullNativeFaraday (f x) _ _
    refine h₀.trans ?_
    rw [Z]
    exact congrArg₂ (fun a b:E=>chartB G x.val a b) (D x u) (D x v)

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_same_original_native_hodge_serves_the_entire_true_DOC
