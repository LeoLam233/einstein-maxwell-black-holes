import C30RTod5OneActualTerminalAngularTensorAndBothGeneratedDriftsKeepEveryLiteralPhysicalFillingChartR3
import C30RTod5TheActualClockZeroRimCarriesTheOldOriginalMetricAsASmoothPositiveBilinearFormInItsOwnPhysicalChartsR8
import C30RSeatEndsTheActuallyNormalizedOrdinaryGeneratorAndItsTrueEinsteinMaxwellTaylorRoomOwnOnePositiveCountingPacketWithTheLiteralSamePhysicalZeroTimeWriterAndNativeLogRadius

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open C30RSeatEnds WedgeEdge ClassificationInput
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "E" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,E)
local notation "I₃" => (RModel.prod I₂)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}

private theorem c30rTod5_true_original_bilinear_metric_symmetry
    (H:ClassificationInput (M:=M) (S:=S))(p:M)(a b:TVec p):H.g p a b=H.g p b a:=by
  obtain ⟨L,read⟩:=H.lorentz p
  rw [read a b,read b a]
  simp only [mul_comm]

def c30rTod5MeasuredOrdinaryAxisAngularScreen
    {C:Type*}[TopologicalSpace C][ChartedSpace E C]
    (H:ClassificationInput (M:=M) (S:=S))(V:ℝ×C→M)(y:C):
    TangentSpace I₂ y→L[ℝ]TangentSpace I₂ y→L[ℝ]ℝ:=
  let L:E→L[ℝ]SpaceTimeModel :=
    (mfderiv I₃ STModel V (0,y)).comp ((0:E→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ E))
  let G:SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ:=H.g (V (0,y))
  G.bilinearComp L L

/-- The ordinary positive-gravity cap uses C=1 and the angular block
of the already given normalized material generator, on its own zero
axis. The angular drift is the derivative of the original motion in
the same chart, with the true sign of the exterior clock. -/
theorem c30rTod5_the_fixed_actual_ordinary_gaussian_produces_the_exact_original_rindler_cap_angular_fields
    (R:OriginalC30RSignedDegreeSection H)
    {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)
    (D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T κ:ℝ)(ch:ChartedSpace E ↥c.val)
    (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(z:ℝ×↥c.val)→TVec (V z))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ):
    letI:ChartedSpace E ↥c.val:=ch
    ∃ G:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val,
      G.Γ=(fun _=>1) ∧ G.γ=c30rTod5MeasuredOrdinaryAxisAngularScreen H V ∧
      (∀y,G.Y y=orientedStationaryTime up 1 •
        mfderiv RModel I₂ (fun t=>D.P.eval t y) 0 (1:ℝ)) ∧ (∀y,G.W y=0):=by
  letI:ChartedSpace E ↥c.val:=ch
  obtain ⟨_,man,_,_,_,_,_,_,ps,vs,_,metric,pos,_⟩:=model
  letI:IsManifold I₂ ∞ ↥c.val:=man
  let J:=fun y:↥c.val=>V (0,y)
  let γ:=c30rTod5MeasuredOrdinaryAxisAngularScreen H V
  have js:ContMDiff I₂ STModel ∞ J:=vs.comp (contMDiff_const.prodMk contMDiff_id)
  have col (y:↥c.val)(a:E):
      mfderiv I₂ STModel J y a=mfderiv I₃ STModel V (0,y) (0,a):=by
    let i (y:↥c.val):ℝ×↥c.val:=(0,y)
    have c₀:HasMFDerivAt I₂ RModel (fun _ : ↥c.val=>(0:ℝ)) y 0:=hasMFDerivAt_const (I:=I₂) (I':=RModel) (0:ℝ) y
    have c₁:HasMFDerivAt I₂ I₂ (id:↥c.val→↥c.val) y (ContinuousLinearMap.id ℝ E):=hasMFDerivAt_id y
    have h:HasMFDerivAt I₂ I₃ i y ((0:E→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ E)):=c₀.prodMk c₁
    have ex:=mfderiv_comp_apply y (vs.contMDiffAt.mdifferentiableAt (by simp)) h.mdifferentiableAt a
    change mfderiv I₂ STModel J y a=_ at ex
    rw [h.mfderiv] at ex
    exact ex
  have Gp(y:↥c.val):0<(1:ℝ) ∧ (∀ a b,γ y a b=γ y b a) ∧ ∀a,a≠0→0<γ y a a:=by
    refine ⟨zero_lt_one,?_,?_⟩
    · intro a b
      change H.g (V (0,y)) (mfderiv I₃ STModel V (0,y) (0,a)) (mfderiv I₃ STModel V (0,y) (0,b)) =
        H.g (V (0,y)) (mfderiv I₃ STModel V (0,y) (0,b)) (mfderiv I₃ STModel V (0,y) (0,a))
      exact c30rTod5_true_original_bilinear_metric_symmetry H (V (0,y)) _ _
    · intro a h
      change 0<H.g (V (0,y)) (mfderiv I₃ STModel V (0,y) (0,a)) (mfderiv I₃ STModel V (0,y) (0,a))
      have m:=metric ((0:ℝ),y) ((0:ℝ),a) ((0:ℝ),a)
      have M:H.g (V (0,y)) (mfderiv I₃ STModel V (0,y) (0,a))
        (mfderiv I₃ STModel V (0,y) (0,a))=H.actualOrdinarySectionForm (fun y:↥c.val=>y.val.val.point) y a a:=by
        have mg:(if up then H else H.horizonTimeReverse).g=H.g:=by cases up <;> rfl
        rw [mg] at m
        exact m
      rw [M]
      exact pos y a h
  have gr (y:↥c.val)(z:E)(Z:z∈(chartAt E y).target)(a b:E):
      let D:=fun w:E=>mfderiv I₂ I₂ (chartAt E y).symm w
      ContDiffAt ℝ ∞ (fun q=>γ ((chartAt E y).symm q) (D q a) (D q b)) z:=by
    intro d
    let e:=chartAt E y
    let f:E→M:=J∘e.symm
    have ei:ContMDiffOn I₂ I₂ ∞ e.symm e.target:=contMDiffOn_chart_symm (I:=I₂) (n:=∞) (x:=y)
    have ss:ContMDiffOn I₂ STModel ∞ f e.target:=js.comp_contMDiffOn ei
    have gs:=c30rTod5_a_smooth_actual_physical_angular_writer_pulls_back_the_same_full_smooth_tensor H.g H.g_smooth f e.target e.open_target ss
    have sm:=((gs.contDiffAt (e.open_target.mem_nhds Z)).clm_apply (contDiffAt_const (c:=a))).clm_apply (contDiffAt_const (c:=b))
    apply sm.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds Z] with x X
    have det(v:E):mfderiv I₂ STModel f x v=mfderiv I₃ STModel V (0,e.symm x) (0,d x v):=
      (mfderiv_comp_apply x (js.contMDiffAt.mdifferentiableAt (by simp))
        ((ei.contMDiffAt (e.open_target.mem_nhds X)).mdifferentiableAt (by simp)) v).trans (col _ _)
    change H.g (V (0,e.symm x)) (mfderiv I₃ STModel V (0,e.symm x) (0,d x a)) (mfderiv I₃ STModel V (0,e.symm x) (0,d x b))=
      H.g (f x) (mfderiv I₂ STModel f x a) (mfderiv I₂ STModel f x b)
    exact congrArg₂ (fun u v:SpaceTimeModel=>H.g (V (0,e.symm x)) u v) (det a).symm (det b).symm
  let B:=C30RTod5FixedNativePhysicalTerminalCapAngles.ofActualAngularActions (fun _=>1) γ Gp contMDiff_const gr
    D.P.eval (fun _ y=>y) D.P.zero (fun _=>rfl) ps contMDiff_snd (orientedStationaryTime up 1)
  refine ⟨B,rfl,rfl,fun _=>rfl,?_⟩
  intro y
  change orientedStationaryTime up 1 • mfderiv RModel I₂ (fun _ : ℝ=>y) 0 (1:ℝ) = 0
  rw [mfderiv_const]
  simp
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_fixed_actual_ordinary_gaussian_produces_the_exact_original_rindler_cap_angular_fields
