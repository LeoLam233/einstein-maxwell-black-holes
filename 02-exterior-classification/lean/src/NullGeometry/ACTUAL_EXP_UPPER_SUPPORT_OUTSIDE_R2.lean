import TOD6_ACTUAL_STATIONARY_EXP
import TOD6_ACTUAL_UPPER_SUPPORT_FIXED_PARAMETER_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
open GeodesicPath
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Physical exponential support limit, with the inverse translates
constructed from the true stationary lift rather than supplied as
one of the assumptions. The chart for the source is chosen above
the selected saturated end. -/
theorem actual_exp_upper_support_outside
    (xFar : SpaceModel) (hFar : H.R < ‖xFar‖) (p q : M)
    {Op Oq : Set SpaceTimeModel} {zp zq : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) Op zp)
    (B : ActualChartIVP (coordTensor H.g q) Oq zq)
    (hp : Op ⊆ (extChartAt STModel p).target)
    (hq : Oq ⊆ (extChartAt STModel q).target)
    (hAbove : ∀ y ∈ Op, (extChartAt STModel p).symm y ∈
      chronoFuture H.g H.timeDirection H.saturatedEnd)
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop)
    {u v : GeodesicState} {uN vN : ℕ → GeodesicState}
    (hu : u ∈ A.domain) (hv : v ∈ B.domain)
    (hU : Tendsto uN atTop (𝓝 u)) (hV : Tendsto vN atTop (𝓝 v))
    (hPair : ∀ᶠ n in atTop, uN n ∈ A.domain ∧ vN n ∈ B.domain ∧
      phaseOut q (vN n) = H.stationaryPhase (τ n) (phaseOut p (uN n))) :
    (extChartAt STModel q).symm (B.exp v) ∉ H.outside := by
  let e := extChartAt STModel p
  let f := extChartAt STModel q
  have h1 : (1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num,le_rfl⟩
  have huO : A.exp u ∈ Op := by
    rw [← A.unitArc_one hu]
    exact (A.unitArc_true hu 1 h1).1
  have hvO : B.exp v ∈ Oq := by
    rw [← B.unitArc_one hv]
    exact (B.unitArc_true hv 1 h1).1
  have hUL : Tendsto (fun n => e.symm (A.exp (uN n))) atTop (𝓝 (e.symm (A.exp u))) :=
    ((continuousOn_extChartAt_symm p).continuousAt
      ((isOpen_extChartAt_target p).mem_nhds (hp huO))).tendsto.comp
      ((A.joint_regular hu).continuousAt.snd.tendsto.comp hU)
  have hVL : Tendsto (fun n => f.symm (B.exp (vN n))) atTop (𝓝 (f.symm (B.exp v))) :=
    ((continuousOn_extChartAt_symm q).continuousAt
      ((isOpen_extChartAt_target q).mem_nhds (hq hvO))).tendsto.comp
      ((B.joint_regular hv).continuousAt.snd.tendsto.comp hV)
  have hBack : Tendsto (fun n => H.flow.eval (-(τ n)) (f.symm (B.exp (vN n))))
      atTop (𝓝 (e.symm (A.exp u))) := by
    apply hUL.congr'
    filter_upwards [hPair] with n hn
    rw [← H.actualChartIVP_stationary_exp (τ n) p q A B hp hq hn.1 hn.2.1 hn.2.2]
    rw [← H.flow.add,neg_add_cancel,H.flow.zero]
  exact H.actual_upper_support_excludes_outside xFar hFar hτ hVL hBack (hAbove _ huO)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_exp_upper_support_outside

