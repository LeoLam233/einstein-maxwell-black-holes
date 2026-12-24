import GEODESIC_ACTUAL_CHART_CONE_R2
import integration_tod3.RestActualNativeSpacetimeTensorPull
import TOD4_S1_ACTUAL_SMOOTH_OBSERVER_ORIGINAL_FUTURE_NATIVE_ROOM
import Mathlib.Analysis.Calculus.ContDiff.Bounds

namespace EMClassification.Tod4
open Set Function Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Along the actual signed normal writer both functions defining the
future unit cone are continuous on the whole open source, including
the original zero face. In the same physical ambient chart the two
velocity reads are df and the actual written observer. The proof
does not introduce a model lapse or an independently chosen observer. -/
theorem c30rTod5_the_original_cone_rows_of_one_smooth_actual_spacetime_room_are_jointly_continuous_with_its_true_observer
    (H:ClassificationInput (M:=M) (S:=S))
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F:E→M) (V:Set E) (vo:IsOpen V) (p:M)
    (onChart:MapsTo F V (extChartAt STModel p).source)
    (smooth:ContMDiffOn 𝓘(ℝ,E) STModel ∞ F V) :
    let J:∀x:E,E→L[ℝ]TVec (F x):=fun x=>mfderiv 𝓘(ℝ,E) STModel F x
    Continuous (fun z:↥V×E=>H.g (F z.1.val) (J z.1.val z.2) (J z.1.val z.2)) ∧
    Continuous (fun z:↥V×E=>H.g (F z.1.val) (J z.1.val z.2) (H.timeDirection (F z.1.val))) := by
  intro J
  let χ:=extChartAt STModel p
  let U:=χ.target
  let g:=chartB (coordTensor H.g p)
  let w:=writtenTime H.timeDirection p
  let f: E→SpaceTimeModel:=χ∘F
  have fU:MapsTo f V U:=fun x hx=>χ.map_source (onChart hx)
  have fS:ContDiffOn ℝ ∞ f V := by
    apply contMDiffOn_iff_contDiffOn.mp
    have ee : ContMDiffOn STModel STModel ∞ χ χ.source := by
      intro y hy
      simpa only [χ, extChartAt_source] using (contMDiffOn_extChartAt (I:=STModel) (n:=∞) (x:=p) y (by simpa only [χ,extChartAt_source] using hy))
    exact ee.comp smooth onChart
  have fc:Continuous (fun z:↥V×E=>f z.1.val) :=
    (continuousOn_iff_continuous_restrict.mp fS.continuousOn).comp continuous_fst
  have dc:Continuous (fun z:↥V×E=>fderiv ℝ f z.1.val) :=
    (continuousOn_iff_continuous_restrict.mp
      (fS.fderiv_of_isOpen vo (m:=∞) (by simp)).continuousOn).comp continuous_fst
  have D:Continuous (fun z:↥V×E=>fderiv ℝ f z.1.val z.2) := dc.clm_apply continuous_snd
  have G:Continuous (fun z:↥V×E=>g (f z.1.val)) := by
    rw [←continuousOn_univ]
    exact (actualChartB_smooth H.g H.g_smooth p).continuousOn.comp fc.continuousOn (fun z _=>fU z.1.property)
  have W:Continuous (fun z:↥V×E=>w (f z.1.val)) := by
    rw [←continuousOn_univ]
    exact (H.direction_continuous p).comp fc.continuousOn (fun z _=>fU z.1.property)
  have df(x:E)(hx:x∈V) :
      fderiv ℝ f x=(chartForward p (F x)).comp (J x) := by
    rw [←mfderiv_eq_fderiv]
    exact mfderiv_comp x (mdifferentiableAt_extChartAt (I:=STModel) (x:=p)
      (by simpa only [extChartAt_source] using onChart hx))
      ((smooth.contMDiffAt (vo.mem_nhds hx)).mdifferentiableAt (by simp))
  have read(x:E)(hx:x∈V)(u v:TVec (F x)):
      g (f x) (chartForward p (F x) u) (chartForward p (F x) v)=H.g (F x) u v := by
    change chartB (coordTensor H.g p) (χ (F x)) (chartForward p (F x) u) (chartForward p (F x) v)=_
    rw [chartB_read_right H.g p (F x) (onChart hx),chartBackward_forward p (F x) (onChart hx)]
  have watch(x:E)(hx:x∈V):w (f x)=chartForward p (F x) (H.timeDirection (F x)) := by
    have same:χ.symm (χ (F x))=F x:=χ.left_inv (onChart hx)
    change (show SpaceTimeModel from mfderiv STModel STModel χ (χ.symm (χ (F x))) (H.timeDirection (χ.symm (χ (F x)))))=_
    rw [same]
    rfl
  constructor
  · refine ((G.clm_apply D).clm_apply D).congr ?_
    intro z
    rw [df z.1.val z.1.property,ContinuousLinearMap.comp_apply]
    exact read z.1.val z.1.property _ _
  · refine ((G.clm_apply D).clm_apply W).congr ?_
    intro z
    rw [df z.1.val z.1.property,ContinuousLinearMap.comp_apply,watch z.1.val z.1.property]
    exact read z.1.val z.1.property _ _

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_cone_rows_of_one_smooth_actual_spacetime_room_are_jointly_continuous_with_its_true_observer
