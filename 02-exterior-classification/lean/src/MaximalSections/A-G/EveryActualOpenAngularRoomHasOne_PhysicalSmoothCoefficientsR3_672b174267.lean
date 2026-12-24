import C30RTod5TheActualTwoDimensionalPositiveScreenPaysItsSmoothOriginalWeakEnergyFactorAndLiteralWeightedDriftPairing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The radius is chosen from the *actual* open room. The same smooth
cutoff extends every local coefficient and every local smooth trial.
There is no change of coefficients or function on the retained ball. -/
theorem c30rTod5_one_actual_angular_room_has_a_single_compact_cutoff_extending_all_local_smooth_scalars_without_changing_the_inner_ball
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
    (U:Set E)(uo:IsOpen U)(z:E)(zu:z∈U):
    ∃ r>0,∃β:E→ℝ,ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧
      Metric.closedBall z r⊆U ∧ tsupport β⊆U ∧ (∀x∈Metric.closedBall z r,β x=1) ∧
      ∀ f:E→ℝ,ContDiffOn ℝ ∞ f U→
        ContDiff ℝ ∞ (fun x=>β x*f x) ∧ HasCompactSupport (fun x=>β x*f x) ∧
        EqOn (fun x=>β x*f x) f (Metric.closedBall z r) := by
  obtain ⟨r,rp,rs⟩:=Metric.mem_nhds_iff.mp (uo.mem_nhds zu)
  let b:ContDiffBump z:={rIn:=r/4,rOut:=r/2,rIn_pos:=by positivity,rIn_lt_rOut:=by linarith}
  have contain:Metric.closedBall z (r/2)⊆U:=by
    intro x X
    apply rs
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp X).trans_lt (by linarith))
  have kc:IsCompact (Metric.closedBall z (r/2)):=isCompact_closedBall _ _
  have ts:tsupport (b:E→ℝ)=Metric.closedBall z (r/2):=b.tsupport_eq
  have small:Metric.closedBall z (r/4)⊆U:=by
    intro x X
    apply contain
    exact Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp X).trans (by linarith))
  have one(x:E)(X:x∈Metric.closedBall z (r/4)):b x=1:=b.one_of_mem_closedBall X
  have fcp:HasCompactSupport (b:E→ℝ):=by
    change IsCompact (tsupport (b:E→ℝ))
    rw [ts]
    exact kc
  refine ⟨r/4,by positivity,(b:E→ℝ),b.contDiff,fcp,small,ts.symm ▸ contain,one,?_⟩
  intro f fs
  let F:=fun x=>b x*f x
  have sub:tsupport F⊆Metric.closedBall z (r/2):=by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x X
    by_contra n
    have h:x∉tsupport (b:E→ℝ):=ts.symm ▸ n
    exact X (show F x=0 by rw [show F x=b x*f x from rfl,image_eq_zero_of_notMem_tsupport h,zero_mul])
  refine ⟨?_,kc.of_isClosed_subset isClosed_closure sub,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases X:x∈U
    · exact b.contDiffAt.mul (fs.contDiffAt (uo.mem_nhds X))
    · have H:x∉tsupport (b:E→ℝ):=fun n=>X (contain (ts ▸ n))
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp H] with x hx
      exact show F x=0 by simp [F,hx]
  · intro x X
    exact show b x*f x=f x by rw [one x X,one_mul]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_actual_angular_room_has_a_single_compact_cutoff_extending_all_local_smooth_scalars_without_changing_the_inner_ball