import integration_tod3.RestActualNativeProductCoordinates
import integration_tod3.RestActualNativeSpacetimeTensorPull

/-! The real stationary product chart through an arbitrary orbit
coordinate window has a genuine full-rank transition into every
ambient chart meeting that window. This is proved from its actual
local inverse, not prescribed as a field on the end. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel Y]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)}

theorem rest_mass_actual_product_native_true_ambient_window
    (W : ℝ×Y≃H.actualOutsideOpen) (e : OpenPartialHomeomorph Y SpaceModel) (c : ℝ) (c0 : c≠0)
    (WC : ContMDiff (RModel.prod CutModel) STModel ∞ W)
    (WI : ContMDiff STModel (RModel.prod CutModel) ∞ W.symm)
    (eC : ContMDiffOn CutModel NativeSpaceModel ∞ e e.source)
    (eI : ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target)
    (z : SpaceTimeModel) (hz : restActualGraphProjection z∈e.target)
    (a : M) (ha : (restMassActualProductChartRead W e c z).val∈(extChartAt STModel a).source) :
    let s := fun x=>(restMassActualProductChartRead W e c x).val
    let f := extChartAt STModel a ∘ s
    let V := (extChartAt STModel a).target∩(extChartAt STModel a).symm ⁻¹' H.outside
    ∃ U : Set SpaceTimeModel,IsOpen U ∧ z∈U ∧ U⊆restActualGraphProjection ⁻¹' e.target ∧
      ContDiffOn ℝ ∞ f U ∧ MapsTo f U V ∧
      (∀ x∈U,IsUnit (actualChartJacobian f x).det) ∧
      ∀ B : MetricField M, EqOn (restMassActualNativeSpacetimeTensorPull s B)
        (actualCoordinatePull f (coordTensor B a)) U := by
  classical
  let X := restActualGraphProjection ⁻¹' e.target
  let A := extChartAt STModel a
  let s₀ := restMassActualProductChartRead W e c
  let s := fun x=>(s₀ x).val
  let w := restMassActualProductChartWrite W e c
  let f := A ∘ s
  let U := X∩s ⁻¹' A.source
  let V : TopologicalSpace.Opens SpaceTimeModel :=
    ⟨A.target∩A.symm ⁻¹' H.outside,
      (continuousOn_extChartAt_symm a).isOpen_inter_preimage (isOpen_extChartAt_target a) H.actualOutside_isOpen⟩
  have s₀C : ContMDiffOn NativeSpaceTimeModel STModel ∞ s₀ X :=
    rest_mass_actual_product_chart_read_smooth W e c WC eI
  have sC : ContMDiffOn NativeSpaceTimeModel STModel ∞ s X :=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn s₀C
  have Uo : IsOpen U := sC.continuousOn.isOpen_inter_preimage
    (e.open_target.preimage restActualGraphProjection.continuous) (isOpen_extChartAt_source a)
  have zu : z∈U := ⟨hz,ha⟩
  have eC₀ : ContMDiffOn STModel NativeSpaceTimeModel ∞ A A.source := by
    simpa only [A,extChartAt_source] using
      (contMDiffOn_extChartAt : ContMDiffOn STModel NativeSpaceTimeModel ∞
        (extChartAt STModel a) (chartAt SpaceTimeModel a).source)
  have fC : ContDiffOn ℝ ∞ f U :=
    contMDiffOn_iff_contDiffOn.mp (eC₀.comp (sC.mono inter_subset_left) (fun _ h=>h.2))
  let B := (fun q : H.actualOutsideOpen=>(W.symm q).2) ⁻¹' e.source
  have Bo : IsOpen B := e.open_source.preimage (continuous_snd.comp WI.continuous)
  have wC : ContMDiffOn STModel NativeSpaceTimeModel ∞ w B :=
    rest_mass_actual_product_chart_write_smooth W e c WI eC
  let sOld : V→H.actualOutsideOpen := fun q=>⟨A.symm q.val,q.property.2⟩
  have sOldC : ContMDiff NativeSpaceTimeModel STModel ∞ sOld := by
    apply (ContMDiff.subtypeVal_comp_iff H.actualOutsideOpen _).mp
    change ContMDiff NativeSpaceTimeModel STModel ∞ (fun q : V=>A.symm q.val)
    have Q : ContMDiffOn NativeSpaceTimeModel STModel ∞ A.symm A.target := contMDiffOn_extChartAt_symm a
    exact Q.comp_contMDiff (contMDiff_subtype_val (I:=NativeSpaceTimeModel) (U:=V)) (fun q=>q.property.1)
  have inB (x : SpaceTimeModel) (hx : x∈U) : s₀ x∈B := by
    change (W.symm (W (c*x 0,e.symm (restActualGraphProjection x)))).2∈e.source
    rw [W.symm_apply_apply]
    exact e.map_target hx.1
  have In (x : SpaceTimeModel) (hx : x∈U) : f x∈V := by
    refine ⟨A.map_source hx.2,?_⟩
    change A.symm (A (s x))∈H.outside
    rw [A.left_inv hx.2]
    exact (s₀ x).property
  have oldEq (x : SpaceTimeModel) (hx : x∈U) : sOld ⟨f x,In x hx⟩=s₀ x :=
    Subtype.ext (A.left_inv hx.2)
  let k : SpaceTimeModel→SpaceTimeModel := fun x=>if h : x∈V then w (sOld ⟨x,h⟩) else 0
  have kE : (fun x : V=>k x.val)=(fun x : V=>w (sOld x)) :=
    funext (fun x=>dite_eq_left x.property)
  have K (x : SpaceTimeModel) (hx : x∈U) : DifferentiableAt ℝ k (f x) := by
    have bx : sOld ⟨f x,In x hx⟩∈B := (oldEq x hx).symm ▸ inB x hx
    have sK : ContMDiffAt NativeSpaceTimeModel NativeSpaceTimeModel ∞ (fun x : V=>k x.val) ⟨f x,In x hx⟩ := by
      rw [kE]
      exact ((wC _ bx).contMDiffAt (Bo.mem_nhds bx)).comp _ sOldC.contMDiffAt
    have J := (contMDiffAt_subtype_iff (I:=NativeSpaceTimeModel) (I':=NativeSpaceTimeModel)
      (U:=V) (f:=k)).mp sK
    exact (contMDiffAt_iff_contDiffAt.mp J).differentiableAt (by simp)
  have inv : EqOn (k ∘ f) id U := by
    intro x hx
    change k (f x)=x
    have e₁ : k (f x)=w (sOld ⟨f x,In x hx⟩) := dite_eq_left (In x hx)
    rw [e₁,oldEq x hx]
    exact rest_mass_actual_product_chart_read_write_exact W e c c0 x hx.1
  have rk (x : SpaceTimeModel) (hx : x∈U) : IsUnit (actualChartJacobian f x).det := by
    have fD := ((fC x hx).contDiffAt (Uo.mem_nhds hx)).differentiableAt (by simp)
    have kD := K x hx
    have invg : (k ∘ f)=ᶠ[𝓝 x] id := (Uo.eventually_mem hx).mono (fun _ h=>inv h)
    have D := (invg.fderiv_eq).trans (fderiv_id (𝕜:=ℝ) (x:=x))
    have J₀ : actualChartJacobian (k ∘ f) x=1 := by
      ext i j
      rw [actual_axis_jacobian _ _ (kD.comp x fD),D]
      change axisRead i (eAxis j)=(1:Matrix Ix4 Ix4 ℝ) i j
      simp [axisRead,eAxis,Matrix.one_apply]
    have J₁ : actualChartJacobian (k ∘ f) x=actualChartJacobian k (f x)*actualChartJacobian f x :=
      actual_chartJacobian_comp k f x kD fD
    rw [J₀] at J₁
    have d := congrArg Matrix.det J₁
    rw [Matrix.det_one,Matrix.det_mul] at d
    apply isUnit_iff_ne_zero.mpr
    intro bad
    rw [bad,mul_zero] at d
    exact one_ne_zero d
  refine ⟨U,Uo,zu,inter_subset_left,fC,In,rk,?_⟩
  intro B x hx
  exact rest_mass_actual_native_spacetime_tensor_reads_any_written_ambient s B x a
    ((sC x hx.1).contMDiffAt ((e.open_target.preimage restActualGraphProjection.continuous).mem_nhds hx.1)) hx.2

#print axioms rest_mass_actual_product_native_true_ambient_window
end
end EMClassification.Tod3.RestHarmonic
