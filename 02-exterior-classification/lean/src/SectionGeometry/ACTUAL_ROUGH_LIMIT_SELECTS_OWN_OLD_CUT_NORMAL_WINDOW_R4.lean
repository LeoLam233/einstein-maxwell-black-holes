import TOD4_S1_ACTUAL_ORIGINAL_ROUGH_CUT_WHOLE_HALF_LINE_ONE_PHYSICAL_CLOCK_R3
import TOD4_S1_ACTUAL_ORIGINAL_NORMAL_ROOM_WITH_SAME_LOCAL_OBSERVER_R2
import TOD4_S1_ACTUAL_ROUGH_LIMIT_FUTURE_CAUSAL_DERIVATIVE_RECHART

open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 900000 in
/-- At any positive time of the same widened-limit curve, local
ordinary chart Lipschitzness, original causal derivatives and true
clock chords produce the exact closed normal trace consumed by the
achronal cut argument. The normal chart is built at the original
event, not stipulated as part of the approximating observations. -/
theorem ClassificationInput.actualS1_same_rough_limit_produces_own_original_normal_window
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y)
    (γ : ℝ→M) (γC : Continuous γ) (t : ℝ) (t0 : 0<t)
    (timelike : H.g (γ t) (V (γ t)) (V (γ t))<0)
    (p : M) (U : Set ℝ) (Uo : IsOpen U) (T : t∈U)
    (src : ∀ s∈U,γ s∈(extChartAt STModel p).source)
    (K : NNReal) (L : LipschitzOnWith K ((extChartAt STModel p)∘γ) U)
    (J : ∀ᵐ s ∂(volume : Measure ℝ),s∈U →
      let e := (extChartAt STModel p)∘γ
      DifferentiableAt ℝ e s ∧ ChartCausal (coordTensor H.g p) (writtenTime H.timeDirection p)
        (e s) (deriv e s))
    (ell : SpaceTimeModel→L[ℝ]ℝ) (m : ℝ) (m0 : 0<m)
    (clock : ∀ s∈U,∀ q∈U,s≤q→m*(q-s)≤ell (extChartAt STModel p (γ q)-extChartAt STModel p (γ s))) :
    Nonempty (ActualS1SameOldCutNativeRoughWindow H V γ t) := by
  let q := γ t
  let z := extChartAt STModel q q
  let g := (extChartAt STModel p)∘γ
  let b := (extChartAt STModel q)∘γ
  obtain ⟨O,_Oo,_zO,ho,⟨A,⟨B⟩⟩,C,CV,auxC,_pos⟩ :=
    H.actualS1_original_event_has_normal_room_for_same_local_observer V q VS timelike
  have eS : γ t∈(extChartAt STModel q).source := mem_extChartAt_source q
  have oldS : γ t∈(extChartAt STModel p).source := src t T
  have jT : g t∈(extChartAt STModel p).target := (extChartAt STModel p).map_source oldS
  have jS : (extChartAt STModel p).symm (g t)∈(extChartAt STModel q).source := by
    change (extChartAt STModel p).symm (extChartAt STModel p (γ t))∈_
    rwa [(extChartAt STModel p).left_inv oldS]
  have Fc := H.actual_rechart_smooth_on_original_overlap p q jT jS
  have Fc₁ : ContDiffAt ℝ 1 (H.rechart p q) (g t) := Fc.of_le (by simp)
  obtain ⟨K₁,W,WN,K₁L⟩ := Fc₁.exists_lipschitzOnWith
  have gC : ContinuousAt g t := (L.continuousOn t T).continuousAt (Uo.mem_nhds T)
  have bC : ContinuousAt b t :=
    ((continuousOn_extChartAt q).continuousAt ((isOpen_extChartAt_source q).mem_nhds eS)).comp γC.continuousAt
  have N : ∀ᶠ s in 𝓝 t,s∈U ∧ γ s∈(extChartAt STModel q).source ∧ g s∈W ∧ b s∈ball z (B.r/2) ∧ 0<s :=
    (show ∀ᶠ s in 𝓝 t,s∈U from Uo.mem_nhds T).and
      ((γC.continuousAt.eventually ((isOpen_extChartAt_source q).mem_nhds eS)).and
        ((gC.eventually WN).and
          ((bC.eventually (isOpen_ball.mem_nhds (show b t∈ball z (B.r/2) from mem_ball_self (half_pos B.r_pos)))).and
            (Ioi_mem_nhds t0))))
  obtain ⟨r,r0,R⟩ := Metric.mem_nhds_iff.mp N
  let a := t-r/2
  let d := t+r/2
  have mid : t∈Ioo a d := ⟨by dsimp [a]; linarith only [r0],by dsimp [d]; linarith only [r0]⟩
  have inc : Icc a d⊆ball t r := fun s S=>by
    rw [mem_ball,Real.dist_eq,abs_lt]
    have L := S.1
    have U := S.2
    dsimp only [a,d] at L U
    constructor <;> linarith only [r0,L,U]
  have ad : a≤d := mid.1.le.trans mid.2.le
  have aa : 0≤a := (R (inc (left_mem_Icc.mpr ad))).2.2.2.2.le
  have qsrc (s : ℝ) (S : s∈Icc a d) : γ s∈(extChartAt STModel q).source :=
    (R (inc S)).2.1
  have same (s : ℝ) (S : s∈Icc a d) : b s=H.rechart p q (g s) := (H.rechart_val (src s (R (inc S)).1) q).symm
  have Bb : LipschitzOnWith (K₁*K) b (Icc a d) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s S u U
    rw [same s S,same u U]
    have H₁ := K₁L.dist_le_mul (g s) (R (inc S)).2.2.1 (g u) (R (inc U)).2.2.1
    have H₂ := L.dist_le_mul s (R (inc S)).1 u (R (inc U)).1
    exact H₁.trans ((mul_le_mul_of_nonneg_left H₂ K₁.coe_nonneg).trans_eq (by push_cast; ring))
  have buf : MapsTo b (Icc a d) (closedBall z (B.r/2)) := fun s S=>ball_subset_closedBall (R (inc S)).2.2.2.1
  have jet : ∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo a d→
      ∃ w,HasDerivAt b w s ∧ ChartCausal (coordTensor H.g q) (writtenTime H.timeDirection q) (b s) w := by
    filter_upwards [J] with s D S
    have SS := Ioo_subset_Icc_self S
    have S₀ := (R (inc SS)).1
    obtain ⟨D₁,D₂⟩ := H.actualS1_same_rough_curve_original_future_derivative_recharts p q γ s γC.continuousAt
      (src s S₀) (qsrc s SS) (D S₀).1 (D S₀).2
    exact ⟨deriv b s,D₁.hasDerivAt,D₂⟩
  have distinct (s : ℝ) (S : s∈Ioo a d) : γ a≠γ s := by
    intro e
    have P := clock a (R (inc (left_mem_Icc.mpr ad))).1 s (R (inc (Ioo_subset_Icc_self S))).1 S.1.le
    rw [e,sub_self,map_zero] at P
    exact (not_le_of_gt (mul_pos m0 (sub_pos.mpr S.1))) P
  exact ⟨⟨q,O,ho,z,A,B,C,CV,C.spray,auxC,C.continuous,a,d,aa,mid,qsrc,
    ⟨⟨K₁*K,Bb⟩,⟨B.r/2,half_lt_self B.r_pos,buf⟩,jet⟩,distinct⟩⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_rough_limit_produces_own_original_normal_window
