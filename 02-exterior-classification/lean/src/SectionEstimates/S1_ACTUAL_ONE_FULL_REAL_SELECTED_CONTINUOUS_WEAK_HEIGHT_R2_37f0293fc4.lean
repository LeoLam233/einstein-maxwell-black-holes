import TOD4_TOD5_S1_ACTUAL_THE_GENUINE_PHYSICAL_TEMPORAL_PRODUCT_BUILDS_ITS_WEAK_HEIGHT_ON_THE_WHOLE_CLOSED_VISIBLE_SCREEN_R2
import TOD4_TOD5_S1_ACTUAL_THE_FOUR_GENUINE_VISIBLE_FORMS_PAY_ONE_SMALL_BUFFERED_EXACT_TEMPORAL_RECTANGLE_R3

open Set Filter Function Topology Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2650000 in
/-- The actual selected visible rectangle has its own weak
height, with old cut and sides read on its exact same lifted
verticals. Both the lower/upper endpoints and the physical
timelike direction belong to that genuine first-clock product. -/
theorem ClassificationInput.actualS1_one_genuine_selected_visible_rectangle_builds_its_continuous_own_weak_height
    (H : ClassificationInput (M:=M) (S:=S))
    (x₀ : H.cutInExterior) (S₀ : ActualS1RetainedOriginalSides H x₀.val)
    (π : X→M) (D : Set X) (payD : MapsTo π D H.outside)
    (p : M) (y₀ : SpaceModel) (t₀ : ℝ)
    (F : OpenPartialHomeomorph (ℝ×SpaceModel) X)
    (E : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel)
    (R : ActualS1ExactVisibleNativeRectangle ((fun z : SpaceModel×ℝ=>F (z.2,z.1)) ⁻¹' D)
      {z | (z.2,z.1)∈F.source} y₀ t₀)
    (ES : ∀ q∈F.source,ContDiffAt ℝ ∞ E q)
    (EP : ∀ q∈F.source,π (F q)∈(extChartAt STModel p).source ∧
      E q=(extChartAt STModel p) (π (F q)))
    (V : ∀ q∈F.source,∃ v,HasDerivAt (fun t=>E (t,q.2)) v q.1 ∧
      ChartTimelike (coordTensor H.g p) (writtenTime H.timeDirection p) (E q) v) :
    let B : Set SpaceModel := {y | y∈ball y₀ R.r∧R.lo y≤R.hi y}
    ∃ h : B→ℝ,Continuous h∧∀ y : B,
      h y∈Icc (R.lo y.val) (R.hi y.val) ∧
      ∀ t∈Ioo (R.lo y.val) (R.hi y.val),F (t,y.val)∈D∧∃ x : H.outside,x.val=π (F (t,y.val)) ∧
        (x∈H.cutComponent x₀.val↔h y=t)∧(t<h y→x∈S₀.past)∧(h y<t→x∈S₀.future) := by
  intro B
  let e := extChartAt STModel p
  let I := Ioo (t₀-R.ρ) (t₀+R.ρ)
  let U := ball y₀ R.r×ˢI
  let W (z : SpaceModel×ℝ) := E (z.2,z.1)
  let J (z : SpaceModel×ℝ) := (z.2,z.1)
  have JS : ContDiff ℝ ∞ J := contDiff_snd.prodMk contDiff_fst
  have read (z : SpaceModel×ℝ) (Z : z∈U) : J z∈F.source := R.buffer Z
  have WS : ContDiffOn ℝ ∞ W U :=
    fun q Q=>((ES (J q) (read q Q)).comp q JS.contDiffAt).contDiffWithinAt
  have WT : MapsTo W U e.target := by
    intro q Q
    obtain ⟨A,B⟩ := EP (J q) (read q Q)
    change E (J q)∈e.target
    rw [B]
    exact e.map_source A
  have point (q : SpaceModel×ℝ) (Q : q∈U) : e.symm (W q)=π (F (J q)) := by
    obtain ⟨A,B⟩ := EP (J q) (read q Q)
    change e.symm (E (J q))=_
    rw [B,e.left_inv A]
  have BI (y : SpaceModel) (Y : y∈ball y₀ R.r) : Ioo (R.lo y) (R.hi y)⊆I :=
    fun _ T=>⟨(R.low_mem y Y).1.trans_lt T.1,T.2.trans_le (R.high_mem y Y).2⟩
  have tim (y : SpaceModel) (Y : y∈B) (t : ℝ) (T : t∈Ioo (R.lo y) (R.hi y)) :
      e.symm (W (y,t))∈H.outside ∧
      ChartTimelike (coordTensor H.g p) (writtenTime H.timeDirection p) (W (y,t)) (fderiv ℝ W (y,t) (0,1)) := by
    have TI := BI y Y.1 T
    have Q : (y,t)∈U := ⟨Y.1,TI⟩
    have D' : F (t,y)∈D := (R.exact_side y Y.1 t TI).mpr T
    refine ⟨?_,?_⟩
    · rw [point (y,t) Q]
      exact payD D'
    obtain ⟨v,DV,vt⟩ := V (J (y,t)) (read (y,t) Q)
    have W' : HasFDerivAt W (fderiv ℝ W (y,t)) (y,t) :=
      ((WS.contDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds Q)).differentiableAt (by simp)).hasFDerivAt
    have jD : HasDerivAt (fun s : ℝ=>(y,s)) (0,1) t :=
      (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
    have D : HasDerivAt (fun s=>E (s,y)) (fderiv ℝ W (y,t) (0,1)) t := W'.comp_hasDerivAt t jD
    have Eq : fderiv ℝ W (y,t) (0,1)=v := D.deriv.symm.trans DV.deriv
    rw [Eq]
    exact vt
  obtain ⟨h,HC,readH⟩ :=
    H.actualS1_genuine_physical_temporal_product_builds_the_continuous_same_weak_graph_on_its_full_closed_visible_screen
      x₀ S₀ p y₀ R.r I isOpen_Ioo W R.lo R.hi WS R.lo_smooth.continuousOn R.hi_smooth.continuousOn
      BI WT tim
  refine ⟨h,HC,?_⟩
  intro y
  obtain ⟨A,B',S⟩ := readH y
  refine ⟨⟨A,B'⟩,?_⟩
  intro t T
  obtain ⟨z,E,P,F',G⟩ := S t T
  have TI := BI y.val y.property.1 T
  have D' := (R.exact_side y.val y.property.1 t TI).mpr T
  refine ⟨D',z,?_,P,F',G⟩
  exact E.trans (point (y.val,t) ⟨y.property.1,TI⟩)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_one_genuine_selected_visible_rectangle_builds_its_continuous_own_weak_height

