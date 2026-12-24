import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TOD2_NORM_ANALYSIS_ACTUAL_PARAMETER_INTEGRAL_AXES
/-! Native finite-dimensional integration on the same compact physical time
window. The material sheet has dimension three, not the four-dimensional
spacetime model; the cutoff interval is the actual locally available one. -/
namespace EMClassification.C30RSeatEnds
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology Interval
noncomputable section
variable {Vdom:Type} [NormedAddCommGroup Vdom] [NormedSpace ℝ Vdom] [ProperSpace Vdom]
variable {F:Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
def physicalSheetParameterLeftFDeriv (K:Vdom×ℝ→F) (w:Vdom×ℝ) :
    Vdom→L[ℝ]F :=
  (fderiv ℝ K w).comp (ContinuousLinearMap.inl ℝ Vdom ℝ)

omit [CompleteSpace F] in
theorem sheet_native_joint_smooth_left_FDeriv (K:Vdom×ℝ→F) (w:Vdom×ℝ)
    (H:ContDiffAt ℝ ∞ K w) : ContDiffAt ℝ ∞ (physicalSheetParameterLeftFDeriv K) w := by
  exact (H.fderiv_right (m:=∞) (by simp)).clm_comp contDiffAt_const

omit [CompleteSpace F] in
theorem sheet_native_joint_smooth_left_slice_hasFDerivAt (K:Vdom×ℝ→F)
    (x:Vdom) (t:ℝ) (H:ContDiffAt ℝ ∞ K (x,t)) :
    HasFDerivAt (fun y=>K (y,t)) (physicalSheetParameterLeftFDeriv K (x,t)) x := by
  let L:=ContinuousLinearMap.inl ℝ Vdom ℝ
  have P : HasFDerivAt (fun y:Vdom=>(y,t)) L x := by
    have J := (hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hasFDerivAt_const (c:=t) x)
    have sameCLM : (ContinuousLinearMap.id ℝ Vdom).prod (0:Vdom→L[ℝ]ℝ)=L := by
      apply ContinuousLinearMap.ext
      intro y
      rfl
    rw [sameCLM] at J
    exact J
  exact (H.differentiableAt (by simp)).hasFDerivAt.comp x P

omit [CompleteSpace F] in
theorem sheet_native_joint_smooth_parameter_slice_continuousOn {lo hi:ℝ}
    (K:Vdom×ℝ→F) (x:Vdom)
    (H:∀t∈Icc lo hi,ContDiffAt ℝ ∞ K (x,t)) :
    ContinuousOn (fun t=>K (x,t)) (Icc lo hi) := by
  intro t T
  have C : ContinuousAt (fun t:ℝ=>(x,t)) t := continuousAt_const.prodMk continuousAt_id
  exact ((H t T).continuousAt.comp (f:=fun t:ℝ=>(x,t)) (x:=t) C).continuousWithinAt

omit [CompleteSpace F] in
theorem sheet_native_smooth_parameter_integral_first_fderiv
    (lo hi:ℝ)(order:lo≤hi) (K:Vdom×ℝ→F) (U:Set Vdom) (o:IsOpen U)
    (H:∀y∈U,∀t∈Icc lo hi,ContDiffAt ℝ ∞ K (y,t)) (x:Vdom) (X:x∈U) :
    HasFDerivAt (fun y=>∫ t in lo..hi,K (y,t))
      (∫ t in lo..hi,physicalSheetParameterLeftFDeriv K (x,t)) x := by
  let V:=Icc lo hi
  let K':=physicalSheetParameterLeftFDeriv K
  have sm (y:Vdom) (Y:y∈U) (t:ℝ) (T:t∈V) : ContDiffAt ℝ ∞ K' (y,t) :=
    sheet_native_joint_smooth_left_FDeriv K _ (H y Y t T)
  have Vi : Ι lo hi⊆V := by
    rw [uIoc_of_le (order)]
    exact Ioc_subset_Icc_self
  have C (y:Vdom) (Y:y∈U) : ContinuousOn (fun t=>K (y,t)) V :=
    sheet_native_joint_smooth_parameter_slice_continuousOn K y (H y Y)
  have C' : ContinuousOn (fun t=>K' (x,t)) V :=
    sheet_native_joint_smooth_parameter_slice_continuousOn K' x (sm x X)
  obtain ⟨ε,ε0,εU⟩ := Metric.isOpen_iff.mp o x X
  let s:=ball x (ε/2)
  let sbar:=closedBall x (ε/2)
  have sU : sbar⊆U := fun y Y=>εU (mem_ball.mpr
    (lt_of_le_of_lt (mem_closedBall.mp Y) (by linarith only [ε0])))
  have sub : s⊆sbar := ball_subset_closedBall
  have HC : ContinuousOn K' (sbar ×ˢ V) :=
    fun y Y=>(sm y.1 (sU Y.1) y.2 Y.2).continuousAt.continuousWithinAt
  obtain ⟨B,Hb⟩ := ((isCompact_closedBall x (ε/2)).prod isCompact_Icc).exists_bound_of_continuousOn HC
  have mF : ∀ᶠ y in 𝓝 x,AEStronglyMeasurable (fun t=>K (y,t)) (volume.restrict (Ι lo hi)) :=
    (show ∀ᶠ y in 𝓝 x,y∈U from o.mem_nhds X).mono
      (fun y Y=>((C y Y).mono Vi).aestronglyMeasurable measurableSet_uIoc)
  have mF' : AEStronglyMeasurable (fun t=>K' (x,t)) (volume.restrict (Ι lo hi)) :=
    (C'.mono Vi).aestronglyMeasurable measurableSet_uIoc
  have hF : IntervalIntegrable (fun t=>K (x,t)) volume lo hi := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (order)]
    exact C x X
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜:=ℝ) (μ:=volume) (F:=fun y t=>K (y,t)) (F':=fun y t=>K' (y,t))
    (s:=s) (bound:=fun _=>B) (ball_mem_nhds x (half_pos ε0)) mF hF mF' ?_
      (continuous_const.intervalIntegrable _ _) ?_
  · exact Eventually.of_forall (fun t T y Y=>Hb (y,t) ⟨sub Y,Vi T⟩)
  · exact Eventually.of_forall (fun t T y Y=>sheet_native_joint_smooth_left_slice_hasFDerivAt K y t
      (H y (sU (sub Y)) t (Vi T)))

theorem sheet_native_smooth_parameter_integral_finite_orders
    (lo hi:ℝ)(order:lo≤hi)(n:ℕ) :
    ∀ (F:Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (K:Vdom×ℝ→F) (U:Set Vdom) (_o:IsOpen U),
      (∀y∈U,∀t∈Icc lo hi,ContDiffAt ℝ ∞ K (y,t)) →
      ContDiffOn ℝ (n:WithTop ℕ∞) (fun y=>∫ t in lo..hi,K (y,t)) U := by
  induction n with
  | zero =>
    intro F _ _ _ K U o H
    simpa only [Nat.cast_zero,contDiffOn_zero] using
      (show ContinuousOn (fun y=>∫ t in lo..hi,K (y,t)) U from
        fun x X=>(sheet_native_smooth_parameter_integral_first_fderiv lo hi order K U o H x X).continuousAt.continuousWithinAt)
  | succ n step =>
    intro F _ _ _ K U o H
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen o]
    refine ⟨fun x X=>(sheet_native_smooth_parameter_integral_first_fderiv lo hi order K U o H x X).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    let K₁:=physicalSheetParameterLeftFDeriv K
    have S : ∀ y∈U,∀t∈Icc lo hi,ContDiffAt ℝ ∞ K₁ (y,t) := fun y Y t T=>
      sheet_native_joint_smooth_left_FDeriv K (y,t) (H y Y t T)
    have Q := step (Vdom→L[ℝ]F) K₁ U o S
    apply Q.congr
    intro x X
    exact (sheet_native_smooth_parameter_integral_first_fderiv lo hi order K U o H x X).fderiv

theorem sheet_native_smooth_parameter_integral_on_open
    (lo hi:ℝ)(order:lo≤hi){F:Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (K:Vdom×ℝ→F) (U:Set Vdom) (o:IsOpen U)
    (H:∀y∈U,∀t∈Icc lo hi,ContDiffAt ℝ ∞ K (y,t)) :
    ContDiffOn ℝ ∞ (fun y=>∫ t in lo..hi,K (y,t)) U := by
  rw [contDiffOn_infty]
  intro n
  exact sheet_native_smooth_parameter_integral_finite_orders lo hi order n F K U o H

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.sheet_native_smooth_parameter_integral_on_open
