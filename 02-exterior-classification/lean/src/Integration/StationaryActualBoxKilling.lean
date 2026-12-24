import integration_tod3.StationaryActualBoxOriginalEquations
import integration_tod3.StationaryActualCovectorPull
import integration_tod3.StationaryActualChartTimeJets
import TOD4_ACTUAL_EXTERIOR_ONE_R6
import TOD4_ORIGINAL_KOMAR_UNSIGNED_R2

/-! The reduced Killing curvature is exactly d(T♭) of the
original spacetime, read in the actual affine-time box. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci StationaryTransform StationaryPrimitive
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {p : H.outside}

def actualOriginalKillingTensor (H : ClassificationInput (M:=M) (S:=S)) : MetricField M :=
  Tod4.actualExteriorOne (fun y=>H.g y (H.T y))

def ActualAffinePhysicalBox.killing (W : ActualAffinePhysicalBox H p) : Cov2 :=
  writtenZetaExterior (writtenStationaryY W.metric)

theorem ActualAffinePhysicalBox.killing_reads_physical
    (W : ActualAffinePhysicalBox H p) (x : SpaceTimeModel) (hx : x∈W.dom) (i j : Ix4) :
    W.killing x i j=W.pullOriginal (actualOriginalKillingTensor H) x i j := by
  let f := W.coordinates
  let g := coordTensor H.g p.val
  let T := Tod4.writtenGenerator H.flow p.val
  let a : WrittenCovector := fun y=>chartB g y (T y)
  have xloc : ∀ᶠ z in 𝓝 x,z∈W.dom := W.dom_open.mem_nhds hx
  have xx := W.chart_original_domain hx
  have fS := ((W.coordinates_smooth x hx).contDiffAt xloc).of_le (show (2:WithTop ENat)≤∞ by simp)
  have hG := actualMetricConnectionAt H.g H.g_smooth H.lorentz p.val (f x) xx.1
  have hT := (Tod4.actualStationaryTensor_lieClosed H H.g H.metric_stationary H.g_smooth p.val
    (f x) xx.1).1
  have aD : DifferentiableAt ℝ a (f x) := (hG.B.differentiableAt (by decide)).clm_apply hT
  have ey (l : Ix4) : (fun z=>writtenStationaryY W.metric z l)=ᶠ[𝓝 x]
      (fun z=>Tod4.sectionPullOne f a z (eAxis l)) := xloc.mono (fun y hy=>
        actual_pull_time_lower g f T y
          (((W.coordinates_smooth y hy).contDiffAt (W.dom_open.mem_nhds hy)).differentiableAt (by simp))
          (W.generator_coordinate y hy) l)
  have Q (l d : Ix4) : chartPartial (fun z=>writtenStationaryY W.metric z l) x d=
      chartPartial (fun z=>Tod4.sectionPullOne f a z (eAxis l)) x d := by
    unfold chartPartial
    rw [(ey l).fderiv_eq]
  have first : W.killing x i j=
      writtenZetaExterior (fun z l=>Tod4.sectionPullOne f a z (eAxis l)) x i j := by
    change chartPartial (fun z=>writtenStationaryY W.metric z j) x i-
      chartPartial (fun z=>writtenStationaryY W.metric z i) x j=_
    rw [Q,Q]
    rfl
  have relation (l m : Ix4) : writtenZetaExterior (fun y d=>a y (eAxis d)) (f x) l m=
      coordTensor (actualOriginalKillingTensor H) p.val (f x) l m :=
    (Tod4.actualKillingTwo_is_exteriorOne H p.val (f x) xx.1 l m).symm
  have mat : writtenZetaExterior (fun y d=>a y (eAxis d)) (f x)=
      coordTensor (actualOriginalKillingTensor H) p.val (f x) := by
    ext l m
    exact relation l m
  rw [first,actual_exterior_covector_chart_pull a f x fS aD]
  unfold actualCoordinatePull
  rw [mat]
  rfl

theorem ActualAffinePhysicalBox.killing_smooth
    (W : ActualAffinePhysicalBox H p) (i j : Ix4) :
    ContDiffOn ℝ ∞ (fun y=>W.killing y i j) W.dom := by
  change ContDiffOn ℝ ∞ (fun y=>chartPartial (fun x=>W.metric x 0 j) y i-
    chartPartial (fun x=>W.metric x 0 i) y j) W.dom
  exact (actual_chartPartial_smoothCoefficients _ W.dom W.dom_open (W.pull_smooth H.g H.g_smooth 0 j) i).sub
    (actual_chartPartial_smoothCoefficients _ W.dom W.dom_open (W.pull_smooth H.g H.g_smooth 0 i) j)

theorem ActualAffinePhysicalBox.killing_stationary
    (W : ActualAffinePhysicalBox H p) (i j : Ix4) :
    translationInvariantOn (eAxis 0) (fun y=>W.killing y i j) W.dom := by
  have st := W.stationary_original_tensor H.g H.metric_stationary
  have hd (i j : Ix4) : DifferentiableOn ℝ (fun y=>W.metric y i j) W.dom :=
    (W.pull_smooth H.g H.g_smooth i j).differentiableOn (by simp)
  have a := actual_stationary_chartPartial_invariant W.metric W.dom W.dom_open st hd i 0 j
  have b := actual_stationary_chartPartial_invariant W.metric W.dom W.dom_open st hd j 0 i
  intro t x hx ht
  change chartPartial (fun y=>W.metric y 0 j) (x+t • eAxis 0) i-
      chartPartial (fun y=>W.metric y 0 i) (x+t • eAxis 0) j=
    chartPartial (fun y=>W.metric y 0 j) x i-chartPartial (fun y=>W.metric y 0 i) x j
  exact congrArg₂ (fun u v : ℝ=>u-v) (a t x hx ht) (b t x hx ht)

#print axioms ActualAffinePhysicalBox.killing_reads_physical
#print axioms ActualAffinePhysicalBox.killing_smooth
#print axioms ActualAffinePhysicalBox.killing_stationary
end
end EMClassification.Tod3.ChartCovariance

