import TOD2_NORM_ANALYSIS_ACTUAL_PARAMETER_INTEGRAL_AXES
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Smooth parameter integration over a *single fixed compact
radial interval*. The kernel only needs to be jointly smooth
at the actual points over the open receiving domain, not on an
artificial extension of the physical chart. -/
namespace EMClassification
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology Interval
noncomputable section
set_option autoImplicit false

variable {F:Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def gncActualParametricLeftFDeriv (K:SpaceTimeModel×ℝ→F) (w:SpaceTimeModel×ℝ) :
    SpaceTimeModel→L[ℝ]F :=
  (fderiv ℝ K w).comp (ContinuousLinearMap.inl ℝ SpaceTimeModel ℝ)

omit [CompleteSpace F] in
theorem gnc_actual_joint_smooth_left_FDeriv (K:SpaceTimeModel×ℝ→F) (w:SpaceTimeModel×ℝ)
    (H:ContDiffAt ℝ ∞ K w) : ContDiffAt ℝ ∞ (gncActualParametricLeftFDeriv K) w := by
  exact (H.fderiv_right (m:=∞) (by simp)).clm_comp contDiffAt_const

omit [CompleteSpace F] in
theorem gnc_actual_joint_smooth_left_slice_hasFDerivAt (K:SpaceTimeModel×ℝ→F)
    (x:SpaceTimeModel) (t:ℝ) (H:ContDiffAt ℝ ∞ K (x,t)) :
    HasFDerivAt (fun y=>K (y,t)) (gncActualParametricLeftFDeriv K (x,t)) x := by
  let L:=ContinuousLinearMap.inl ℝ SpaceTimeModel ℝ
  have P : HasFDerivAt (fun y:SpaceTimeModel=>(y,t)) L x := by
    have J := (hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hasFDerivAt_const (c:=t) x)
    have E : (ContinuousLinearMap.id ℝ SpaceTimeModel).prod (0:SpaceTimeModel→L[ℝ]ℝ)=L := by
      apply ContinuousLinearMap.ext
      intro y
      rfl
    rw [E] at J
    exact J
  exact (H.differentiableAt (by simp)).hasFDerivAt.comp x P

omit [CompleteSpace F] in
theorem gnc_actual_joint_smooth_parameter_slice_continuousOn
    (K:SpaceTimeModel×ℝ→F) (x:SpaceTimeModel)
    (H:∀t∈Icc (0:ℝ) 1,ContDiffAt ℝ ∞ K (x,t)) :
    ContinuousOn (fun t=>K (x,t)) (Icc (0:ℝ) 1) := by
  intro t T
  have C : ContinuousAt (fun t:ℝ=>(x,t)) t := continuousAt_const.prodMk continuousAt_id
  exact ((H t T).continuousAt.comp (f:=fun t:ℝ=>(x,t)) (x:=t) C).continuousWithinAt

set_option maxHeartbeats 1200000 in
omit [CompleteSpace F] in
theorem gnc_actual_smooth_parameter_integral_first_fderiv
    (K:SpaceTimeModel×ℝ→F) (U:Set SpaceTimeModel) (o:IsOpen U)
    (H:∀y∈U,∀t∈Icc (0:ℝ) 1,ContDiffAt ℝ ∞ K (y,t)) (x:SpaceTimeModel) (X:x∈U) :
    HasFDerivAt (fun y=>∫ t in (0:ℝ)..1,K (y,t))
      (∫ t in (0:ℝ)..1,gncActualParametricLeftFDeriv K (x,t)) x := by
  let V:=Icc (0:ℝ) 1
  let K':=gncActualParametricLeftFDeriv K
  have sm (y:SpaceTimeModel) (Y:y∈U) (t:ℝ) (T:t∈V) : ContDiffAt ℝ ∞ K' (y,t) :=
    gnc_actual_joint_smooth_left_FDeriv K _ (H y Y t T)
  have Vi : Ι (0:ℝ) 1⊆V := by
    rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)]
    exact Ioc_subset_Icc_self
  have C (y:SpaceTimeModel) (Y:y∈U) : ContinuousOn (fun t=>K (y,t)) V :=
    gnc_actual_joint_smooth_parameter_slice_continuousOn K y (H y Y)
  have C' : ContinuousOn (fun t=>K' (x,t)) V :=
    gnc_actual_joint_smooth_parameter_slice_continuousOn K' x (sm x X)
  obtain ⟨ε,ε0,εU⟩ := Metric.isOpen_iff.mp o x X
  let s:=ball x (ε/2)
  let sbar:=closedBall x (ε/2)
  have sU : sbar⊆U := fun y Y=>εU (mem_ball.mpr
    (lt_of_le_of_lt (mem_closedBall.mp Y) (by linarith only [ε0])))
  have sub : s⊆sbar := ball_subset_closedBall
  have HC : ContinuousOn K' (sbar ×ˢ V) :=
    fun y Y=>(sm y.1 (sU Y.1) y.2 Y.2).continuousAt.continuousWithinAt
  obtain ⟨B,Hb⟩ := ((isCompact_closedBall x (ε/2)).prod isCompact_Icc).exists_bound_of_continuousOn HC
  have mF : ∀ᶠ y in 𝓝 x,AEStronglyMeasurable (fun t=>K (y,t)) (volume.restrict (Ι (0:ℝ) 1)) :=
    (show ∀ᶠ y in 𝓝 x,y∈U from o.mem_nhds X).mono
      (fun y Y=>((C y Y).mono Vi).aestronglyMeasurable measurableSet_uIoc)
  have mF' : AEStronglyMeasurable (fun t=>K' (x,t)) (volume.restrict (Ι (0:ℝ) 1)) :=
    (C'.mono Vi).aestronglyMeasurable measurableSet_uIoc
  have hF : IntervalIntegrable (fun t=>K (x,t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]
    exact C x X
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜:=ℝ) (μ:=volume) (F:=fun y t=>K (y,t)) (F':=fun y t=>K' (y,t))
    (s:=s) (bound:=fun _=>B) (ball_mem_nhds x (half_pos ε0)) mF hF mF' ?_
      (continuous_const.intervalIntegrable _ _) ?_
  · exact Eventually.of_forall (fun t T y Y=>Hb (y,t) ⟨sub Y,Vi T⟩)
  · exact Eventually.of_forall (fun t T y Y=>gnc_actual_joint_smooth_left_slice_hasFDerivAt K y t
      (H y (sU (sub Y)) t (Vi T)))

end
end EMClassification
#print axioms EMClassification.gnc_actual_joint_smooth_left_FDeriv
#print axioms EMClassification.gnc_actual_smooth_parameter_integral_first_fderiv
