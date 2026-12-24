import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_RADIAL_EXPONENTIAL_WITH_ANY_INITIAL_PHYSICAL_VECTOR_TENDS_TO_ITS_LAUNCH_POINT_R2
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- Continuity at nonzero positive radii, not only at the zero section:
the same local IVP, chart variables and actual physical Exp are used.
Smoothness of the parameter space is unnecessary. -/
theorem ClassificationInput.other_end_actual_true_physical_exp_is_continuous_at_any_admissible_moving_chart_phase
    (H : ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P]
    (b:P→M) (N:(y:P)→TVec (b y)) (s:P→ℝ) (x:P) (p:M)
    {o:SpaceTimeModel} (A:ActualChartIVP (coordTensor H.g p) (extChartAt STModel p).target o)
    (hb:ContinuousAt b x) (hs:ContinuousAt s x) (he:b x∈(extChartAt STModel p).source)
    (hN:ContinuousAt (fun y => chartForward p (b y) (N y)) x)
    (hDom:((extChartAt STModel p) (b x),s x • chartForward p (b x) (N x))∈A.domain) :
    ContinuousAt (fun y => H.actualExpBase (b y,s y • N y)) x := by
  let e := extChartAt STModel p
  let v := fun y => chartForward p (b y) (N y)
  let m := fun y => (e (b y),s y • v y)
  have hc := (continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds he)
  have hM : ContinuousAt m x := (hc.comp (f:=b) hb).prodMk (hs.smul hN)
  have hE : ContinuousAt A.exp (m x) := (A.joint_regular hDom).snd.continuousAt
  have hPos := hE.comp (f:=m) hM
  have ht : A.exp (m x)∈e.target := by
    rw [←A.unitArc_one hDom]
    exact (A.unitArc_true hDom 1 (by constructor <;> norm_num)).1
  have hInv := (continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds ht)
  have hC := hInv.comp (f:=fun y => A.exp (m y)) hPos
  refine hC.congr ?_
  filter_upwards [hb.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds he),
    hM.preimage_mem_nhds (A.domain_open.mem_nhds hDom)] with y hy hm
  have hId : phaseOut p (m y)=(b y,s y • N y) := by
    apply Prod.ext (e.left_inv hy)
    have h' := (mfderiv STModel STModel e.symm (e (b y))).map_smul (s y) (v y)
    exact h'.trans (congrArg (fun w : SpaceTimeModel => s y • w) (chartBackward_forward p (b y) hy (N y)))
  exact (H.actualExpBase_eq_written_launch p A (Subset.refl _) hm).symm.trans (congrArg H.actualExpBase hId)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_true_physical_exp_is_continuous_at_any_admissible_moving_chart_phase
