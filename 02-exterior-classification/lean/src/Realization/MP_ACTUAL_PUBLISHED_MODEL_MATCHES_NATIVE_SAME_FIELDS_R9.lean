import TOD2_REALIZATION_ACTUAL_OPEN_EUCLIDEAN_EXTERIOR_CHART_DIFFEO_R5
import TOD2_REALIZATION_MP_ACTUAL_CARTESIAN_EXTERIOR_PHYSICAL_FARADAY_BILINEAR_R5

/-! The models used by the target are the exact same far and inner
MP fields in the original Cartesian exterior furnished by the ambient. -/
namespace EMClassification.MPCenters
open Set Function Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1520000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_published_region_is_same_native_Cartesian_exterior (P:MPCenters k):
    MPregion P=(P.actualMPExteriorOpen:Set E) := by
  ext x
  constructor
  · intro X Z
    obtain ⟨i,I⟩:=Z
    exact X i I.symm
  · intro X i I
    exact X ⟨i,I.symm⟩

theorem mp_actual_published_Cartesian_both_tensors_are_the_same_exact_native_tensors
    (P:MPCenters k) (x:P.actualMPExteriorOpen) :
    MPmatrix P false x.val=P.actualMPFullNativeMetric x.val∧
    MPmatrix P true x.val=P.actualMPFullNativeFaraday x.val := by
  have X : x.val∈MPregion P:=mp_actual_published_region_is_same_native_Cartesian_exterior P ▸ x.property
  constructor
  · ext i j
    unfold MPmatrix
    rw [dite_eq_left X]
    change P.metric (MPchartPoint P X) (MPslots (eAxis i)) (MPslots (eAxis j))=
      P.actualMPFullNativeMetric x.val i j
    exact (P.actual_mp_manifold_ext_metric_bilinear x (eAxis i) (eAxis j)).symm.trans
      (chartB_axes P.actualMPFullNativeMetric x.val i j)
  · ext i j
    unfold MPmatrix
    rw [dite_eq_left X]
    change P.maxwell (MPchartPoint P X).2 (MPslots (eAxis i)) (MPslots (eAxis j))=
      P.actualMPFullNativeFaraday x.val i j
    exact (P.actual_mp_cartesian_original_Faraday_bilinear x (eAxis i) (eAxis j)).symm.trans
      (chartB_axes P.actualMPFullNativeFaraday x.val i j)

private theorem actualMPChartB_eq_matrixBilinear (G:Cov2) (x u v:E) :
    chartB G x u v=matrixBilinear (G x) u v := by
  refine (chartB_eval G x u v).trans ?_
  unfold matrixBilinear
  simp only [mul_assoc]

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace S]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem mp_actual_same_original_exterior_satisfies_published_zero_angle_match
    (P:MPCenters k) (H:ClassificationInput (M:=M) (S:=S))
    (f:P.actualMPExteriorOpen→M) (F:IsOpenEmbedding f) (x₀:P.actualMPExteriorOpen)
    (FA:∀x,installedOpenChart («E»:=E) f F x∈atlas E M)
    (HD:H.outside=range f)
    (J:P.actualMPExteriorOpen→E≃L[ℝ]E) (DJ:∀x,(J x).toContinuousLinearMap=mfderiv STModel STModel f x)
    (Hg:∀x u v,H.g (f x) (J x u) (J x v)=P.actualMPManifoldExteriorMetric x u v)
    (HF:∀x u v,H.F (f x) (J x u) (J x v)=P.actualMPManifoldExteriorFaraday x u v)
    (HT:∀x,H.T (f x)=J x (eAxis 0))
    (N:NormalizesAtEnd H 1) :
    ∃C:ChartDiffeo H.outside (MPregion P),
      MatchesMPInAt H P 1 0 C∧
      (∀x:P.actualMPExteriorOpen,C.toFun (f x)=x.val∧C.invFun x.val=f x)∧
      (∀x:P.actualMPExteriorOpen,∀u:E,(mfderiv STModel STModel C.toFun (f x) (J x u):E)=u)∧
      ∀x:P.actualMPExteriorOpen,∀u:E,(mfderiv STModel STModel C.invFun x.val u:E)=J x u := by
  obtain ⟨D,D₀,D₁,D₂⟩:=original_actual_open_Euclidean_embedding_has_native_chartDiffeo
    P.actualMPExteriorOpen f F x₀ FA J DJ
  let C:ChartDiffeo H.outside (MPregion P):=
    {toFun:=D.toFun
     invFun:=D.invFun
     mapsTo:=by simpa only [HD,mp_actual_published_region_is_same_native_Cartesian_exterior] using D.mapsTo
     mapsInv:=by simpa only [HD,mp_actual_published_region_is_same_native_Cartesian_exterior] using D.mapsInv
     left_inv:=by simpa only [HD] using D.left_inv
     right_inv:=by simpa only [mp_actual_published_region_is_same_native_Cartesian_exterior] using D.right_inv
     smooth:=by simpa only [HD] using D.smooth
     inv_smooth:=by simpa only [mp_actual_published_region_is_same_native_Cartesian_exterior] using D.inv_smooth}
  refine ⟨C,⟨N,?_⟩,D₀,D₁,D₂⟩
  intro y Y
  have Y₀ : y∈range f:=HD ▸ Y
  obtain ⟨x,rfl⟩:=Y₀
  let A:E→L[ℝ]E:=mfderiv STModel STModel C.toFun (f x)
  have D₃ (u:E):A u=(J x).symm u:=by
    calc
      A u=A (J x ((J x).symm u)):=congrArg (fun v:E=>A v) ((J x).apply_symm_apply u).symm
      _=(J x).symm u:=D₁ x _
  have E₀ : C.toFun (f x)=x.val:=(D₀ x).1
  have gg (u v:E):H.g (f x) u v=P.actualMPManifoldExteriorMetric x (A u) (A v):=by
    calc
      _=H.g (f x) (J x ((J x).symm u)) (J x ((J x).symm v)):=
        congrArg₂ (fun a b:E=>H.g (f x) a b) ((J x).apply_symm_apply u).symm ((J x).apply_symm_apply v).symm
      _=_:=(Hg x _ _).trans (congrArg₂ (fun a b:E=>P.actualMPManifoldExteriorMetric x a b) (D₃ u).symm (D₃ v).symm)
  have ff (u v:E):H.F (f x) u v=P.actualMPManifoldExteriorFaraday x (A u) (A v):=by
    calc
      _=H.F (f x) (J x ((J x).symm u)) (J x ((J x).symm v)):=
        congrArg₂ (fun a b:E=>H.F (f x) a b) ((J x).apply_symm_apply u).symm ((J x).apply_symm_apply v).symm
      _=_:=(HF x _ _).trans (congrArg₂ (fun a b:E=>P.actualMPManifoldExteriorFaraday x a b) (D₃ u).symm (D₃ v).symm)
  obtain ⟨G₀,F₀⟩:=P.mp_actual_published_Cartesian_both_tensors_are_the_same_exact_native_tensors x
  refine ⟨?_,?_,?_⟩
  · change A ((1:ℝ) • H.T (f x))=eAxis 0
    rw [one_smul,HT]
    exact D₁ x _
  · intro u v
    change H.g (f x) u v=matrixBilinear (MPmatrix P false (C.toFun (f x))) (A u) (A v)
    refine (gg (u:E) (v:E)).trans ?_
    rw [E₀,G₀]
    exact actualMPChartB_eq_matrixBilinear P.actualMPFullNativeMetric x.val (A (u:E)) (A (v:E))
  · intro u v
    simp only [Real.cos_zero,Real.sin_zero,one_mul,zero_mul,add_zero]
    change H.F (f x) u v=matrixBilinear (MPmatrix P true (C.toFun (f x))) (A u) (A v)
    refine (ff (u:E) (v:E)).trans ?_
    rw [E₀,F₀]
    exact actualMPChartB_eq_matrixBilinear P.actualMPFullNativeFaraday x.val (A (u:E)) (A (v:E))

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_published_region_is_same_native_Cartesian_exterior
#print axioms EMClassification.MPCenters.mp_actual_published_Cartesian_both_tensors_are_the_same_exact_native_tensors
#print axioms EMClassification.MPCenters.mp_actual_same_original_exterior_satisfies_published_zero_angle_match
