import integration_tod3.RestActualNativeProductAmbientWindow

/-! Inverse written coordinates of the same actual stationary DOC product.
The metric below is obtained by true pullback; the rank and both readouts
come from the same inverse on the actual original ambient open patch. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2350000

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel Y]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)}

theorem rest_mass_actual_product_native_true_inverse_ambient_window
    (W : ℝ×Y≃H.actualOutsideOpen) (e : OpenPartialHomeomorph Y SpaceModel) (c : ℝ) (c0 : c≠0)
    (WC : ContMDiff (RModel.prod CutModel) STModel ∞ W)
    (WI : ContMDiff STModel (RModel.prod CutModel) ∞ W.symm)
    (eC : ContMDiffOn CutModel NativeSpaceModel ∞ e e.source)
    (eI : ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target)
    (a : M) :
    let A := extChartAt STModel a
    let B := {x|x∈A.target∧A.symm x∈H.outside}
    let s := fun z=>(restMassActualProductChartRead W e c z).val
    let X := restActualGraphProjection ⁻¹' e.target
    ∃ V : Set SpaceTimeModel,∃ k : SpaceTimeModel→SpaceTimeModel,
      IsOpen V ∧ V⊆B ∧ ContDiffOn ℝ ∞ k V ∧ MapsTo k V X ∧
      (∀ x∈V,IsUnit (actualChartJacobian k x).det) ∧
      (∀ x (hx : x∈B),x∈V ↔ (W.symm ⟨A.symm x,hx.2⟩).2∈e.source) ∧
      (∀ x (hx : x∈B),x∈V→k x=restMassActualProductChartWrite W e c ⟨A.symm x,hx.2⟩) ∧
      (∀ x∈V,s (k x)=A.symm x) ∧
      ∀ G : MetricField M,EqOn (coordTensor G a)
        (actualCoordinatePull k (restMassActualNativeSpacetimeTensorPull s G)) V := by
  classical
  let A := extChartAt STModel a
  let B : TopologicalSpace.Opens SpaceTimeModel :=
    ⟨A.target∩A.symm ⁻¹' H.outside,
      (continuousOn_extChartAt_symm a).isOpen_inter_preimage (isOpen_extChartAt_target a) H.actualOutside_isOpen⟩
  let s := fun z=>(restMassActualProductChartRead W e c z).val
  let f := A ∘ s
  let X := restActualGraphProjection ⁻¹' e.target
  let p : B→H.actualOutsideOpen := fun x=>⟨A.symm x.val,x.property.2⟩
  have pC : ContMDiff NativeSpaceTimeModel STModel ∞ p := by
    apply (ContMDiff.subtypeVal_comp_iff H.actualOutsideOpen _).mp
    change ContMDiff NativeSpaceTimeModel STModel ∞ (fun x : B=>A.symm x.val)
    have J : ContMDiffOn NativeSpaceTimeModel STModel ∞ A.symm A.target := contMDiffOn_extChartAt_symm a
    exact J.comp_contMDiff (contMDiff_subtype_val (I:=NativeSpaceTimeModel) (U:=B)) (fun x=>x.property.1)
  let E := (fun q : H.actualOutsideOpen=>(W.symm q).2) ⁻¹' e.source
  have Eo : IsOpen E := e.open_source.preimage (continuous_snd.comp WI.continuous)
  let V := Subtype.val '' (p ⁻¹' E)
  have Vo : IsOpen V := B.isOpen.isOpenMap_subtype_val _ (Eo.preimage pC.continuous)
  have VB : V⊆B := fun _ ⟨q,_,hq⟩=>hq ▸ q.property
  have mem (x : SpaceTimeModel) (hx : x∈B) :
      x∈V ↔ (W.symm ⟨A.symm x,hx.2⟩).2∈e.source := by
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hq
    · exact fun h=>⟨⟨x,hx⟩,h,rfl⟩
  let w := restMassActualProductChartWrite W e c
  let k : SpaceTimeModel→SpaceTimeModel := fun x=>if h : x∈B then w (p ⟨x,h⟩) else 0
  have rk (x : SpaceTimeModel) (hx : x∈B) :
      k x=w ⟨A.symm x,hx.2⟩ := dite_eq_left hx
  have kE : (fun x : B=>k x.val)=(fun x : B=>w (p x)) :=
    funext (fun x=>dite_eq_left x.property)
  have wC : ContMDiffOn STModel NativeSpaceTimeModel ∞ w E :=
    rest_mass_actual_product_chart_write_smooth W e c WI eC
  have kAt (x : SpaceTimeModel) (hx : x∈V) : ContDiffAt ℝ ∞ k x := by
    have ex : p ⟨x,VB hx⟩∈E := (mem x (VB hx)).mp hx
    have j : ContMDiffAt NativeSpaceTimeModel NativeSpaceTimeModel ∞
        (fun x : B=>k x.val) ⟨x,VB hx⟩ := by
      rw [kE]
      exact ((wC _ ex).contMDiffAt (Eo.mem_nhds ex)).comp _ pC.contMDiffAt
    exact contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_subtype_iff
      (I:=NativeSpaceTimeModel) (I':=NativeSpaceTimeModel) (U:=B) (f:=k)).mp j)
  have into (x : SpaceTimeModel) (hx : x∈V) : k x∈X := by
    change restActualGraphProjection (k x)∈e.target
    rw [rk x (VB hx)]
    unfold w restMassActualProductChartWrite
    rw [rest_actual_graph_projection_slice]
    exact e.map_source ((mem x (VB hx)).mp hx)
  have same (x : SpaceTimeModel) (hx : x∈V) : s (k x)=A.symm x := by
    unfold s
    rw [rk x (VB hx)]
    exact congrArg Subtype.val
      (rest_mass_actual_product_chart_write_read_exact W e c c0 _
        ((mem x (VB hx)).mp hx))
  have idf (x : SpaceTimeModel) (hx : x∈V) : f (k x)=x := by
    change A (s (k x))=x
    rw [same x hx,A.right_inv (VB hx).1]
  have chain (x : SpaceTimeModel) (hx : x∈V) :
      actualChartJacobian f (k x)*actualChartJacobian k x=1 ∧
        ∀ G : MetricField M, restMassActualNativeSpacetimeTensorPull s G (k x)=
          actualCoordinatePull f (coordTensor G a) (k x) := by
    have hs : s (k x)∈A.source := same x hx ▸ A.map_target (VB hx).1
    obtain ⟨Q,Qo,jQ,_,fC,_,_,fread⟩ := rest_mass_actual_product_native_true_ambient_window
      W e c c0 WC WI eC eI (k x) (into x hx) a hs
    have fD : DifferentiableAt ℝ f (k x) :=
      ((fC _ jQ).contDiffAt (Qo.mem_nhds jQ)).differentiableAt (by simp)
    have kD := (kAt x hx).differentiableAt (by simp)
    have all : (f ∘ k)=ᶠ[𝓝 x] id := (Vo.eventually_mem hx).mono idf
    have D := all.fderiv_eq.trans (fderiv_id (𝕜:=ℝ) (x:=x))
    have I : actualChartJacobian (f ∘ k) x=1 := by
      ext i j
      rw [actual_axis_jacobian _ _ (fD.comp x kD),D]
      change axisRead i (eAxis j)=(1:Matrix Ix4 Ix4 ℝ) i j
      simp [axisRead,eAxis,Matrix.one_apply]
    have j : actualChartJacobian (f ∘ k) x=actualChartJacobian f (k x)*actualChartJacobian k x :=
      actual_chartJacobian_comp f k x fD kD
    exact ⟨j.symm.trans I,fun G=>fread G jQ⟩
  refine ⟨V,k,Vo,VB,fun x hx=>(kAt x hx).contDiffWithinAt,into,?_,mem,fun x h _=>rk x h,same,?_⟩
  · intro x hx
    have D := congrArg Matrix.det (chain x hx).1
    rw [Matrix.det_mul,Matrix.det_one] at D
    apply isUnit_iff_ne_zero.mpr
    intro bad
    rw [bad,mul_zero] at D
    exact zero_ne_one D
  · intro G x hx
    change coordTensor G a x=(actualChartJacobian k x).transpose*
      restMassActualNativeSpacetimeTensorPull s G (k x)*actualChartJacobian k x
    rw [(chain x hx).2 G]
    change coordTensor G a x=(actualChartJacobian k x).transpose*
      ((actualChartJacobian f (k x)).transpose*coordTensor G a (f (k x))*actualChartJacobian f (k x))*
      actualChartJacobian k x
    rw [idf x hx]
    let F := actualChartJacobian f (k x)
    let K := actualChartJacobian k x
    change coordTensor G a x=K.transpose*(F.transpose*coordTensor G a x*F)*K
    calc
      coordTensor G a x=(F*K).transpose*coordTensor G a x*(F*K) := by
        rw [(chain x hx).1,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
      _=_ := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]

#print axioms rest_mass_actual_product_native_true_inverse_ambient_window
end
end EMClassification.Tod3.RestHarmonic
