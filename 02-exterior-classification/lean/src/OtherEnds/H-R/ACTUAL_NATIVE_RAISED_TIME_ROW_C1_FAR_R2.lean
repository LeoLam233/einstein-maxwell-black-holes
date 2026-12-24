import TOD6_OTHER_END_ACTUAL_NATIVE_RAISED_TIME_ROW_FIRST_PRICE_R8
import TOD6_OTHER_END_ACTUAL_NATIVE_JOINT_METRIC_SKEW_FIRST_PRICE_R6
import TOD2_ANY_END_KID_19_R3
open Set Filter Function Matrix EMClassification.Tod4
open scoped Topology Manifold ContDiff Matrix
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The genuine raised signed time row is C¹ on the actual far cut.
This keeps the derivative continuous for the local signed-pressure
root calculation, not merely pointwise bounded. -/
theorem OriginalKIDEndContext.other_end_actual_native_raised_time_row_is_C1_far
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (s : ℝ) (dual : Bool) :
    ∃ R ≥ max Q.R 1, ∀ x : SpaceModel, R < ‖x‖ →
      ∀ i : Ix3, ContDiffAt ℝ 1 (fun y => otherEndNativeRaisedTimeRow s dual i
        (Q.actualOtherEndNativeFrameMetric y,Q.actualOtherEndNativeKillingSkewMatrix y)) x := by
  obtain ⟨R,hR,hLocal⟩ := Q.norm_original_far_selected_chart_supply
  obtain ⟨r,_,_,_,hKID⟩ := Q.norm_original_full_KID_rates
  obtain ⟨R₂,_,hBlock⟩ := Q.actual_other_end_native_metric_is_original_cut_block
  let l := comap (fun y : SpaceModel => ‖y‖) atTop
  have hRad : Tendsto (fun y : SpaceModel => ‖y‖) l atTop :=
    tendsto_comap_iff.mp (tendsto_id : Tendsto id l l)
  let G : SpaceModel → OtherEndNativeArray := fun y => Q.actualOtherEndNativeFrameMetric y
  let g₀ : OtherEndNativeArray := Tod4.ηLorentzFour
  have hGL : Tendsto G l (𝓝 g₀) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr
      ((Q.actual_other_end_both_native_metric_limits_on_filter l id hRad).1 i))
  let O₀ : Set OtherEndNativeArray := {q | (Matrix.of q : FourMatrix).det < 0}
  have hO₀ : IsOpen O₀ := by
    apply isOpen_lt _ continuous_const
    change Continuous (fun q : OtherEndNativeArray => (Matrix.of q : FourMatrix).det)
    simp only [Matrix.det_apply']
    fun_prop
  have hg₀ : g₀ ∈ O₀ := by
    change Tod4.ηLorentzFour.det < 0
    rw [Tod4.ηLorentzFour_det]
    norm_num
  have hN : ∀ᶠ y in l, G y ∈ O₀ := hGL (hO₀.mem_nhds hg₀)
  obtain ⟨R₃,hR₃⟩ : ∃ z : ℝ, ∀ y : SpaceModel, z ≤ ‖y‖ → G y ∈ O₀ := by
    rw [Filter.eventually_comap] at hN
    obtain ⟨z,hz⟩ := eventually_atTop.mp hN
    exact ⟨z,fun y hy => hz (‖y‖) hy y rfl⟩
  let R₄ := max (max R r) (max R₂ R₃)
  refine ⟨R₄,hR.trans ((le_max_left R r).trans (le_max_left _ _)),?_⟩
  intro x hx i
  have hxR : R < ‖x‖ := ((le_max_left R r).trans (le_max_left (max R r) (max R₂ R₃))).trans_lt hx
  have hxr : r < ‖x‖ := ((le_max_right R r).trans (le_max_left (max R r) (max R₂ R₃))).trans_lt hx
  have hx₂ : R₂ < ‖x‖ := ((le_max_left R₂ R₃).trans (le_max_right (max R r) (max R₂ R₃))).trans_lt hx
  have hx₃ : R₃ < ‖x‖ := ((le_max_right R₂ R₃).trans (le_max_right (max R r) (max R₂ R₃))).trans_lt hx
  let p := Q.selectedEnd.ι x
  let O := anyEnd_normEndTailGerm Q p R
  obtain ⟨_,hxO,hOut,hDom,_,_⟩ := hLocal x hxR
  have hF (a b : Ix4) : ContDiffAt ℝ 1 (fun y => Q.actualOtherEndNativeKillingSkewMatrix y a b) x :=
    (hKID x hxr 0 a b).1.2
  have hS (a b : Ix3) : ContDiffAt ℝ 1 (fun y => Q.endMetric y a b) x :=
    (Q.norm_actual_original_endMetric_contDiffAt_top p (hOut x hxO) (hDom x hxO) a b).of_le (by simp)
  let J : SpaceModel → OtherEndNativeArray × OtherEndNativeArray :=
    fun y => (Q.actualOtherEndNativeFrameMetric y,Q.actualOtherEndNativeKillingSkewMatrix y)
  have hNeg : (Matrix.of (J x).1 : FourMatrix).det < 0 := hR₃ x hx₃.le
  have hG (a b : Ix4) : ContDiffAt ℝ 1 (fun y => Q.actualOtherEndNativeFrameMetric y a b) x := by
    have hRead : (fun y => otherEndNormalCutBlock (Q.endMetric y) a b) =ᶠ[𝓝 x]
        (fun y => Q.actualOtherEndNativeFrameMetric y a b) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx₂] with y hy
      exact congrFun (congrFun (hBlock y hy).symm a) b
    apply ContDiffAt.congr_of_eventuallyEq _ hRead.symm
    cases a using Fin.cases <;> cases b using Fin.cases <;>
      simp only [otherEndNormalCutBlock,Fin.cases_zero,Fin.cases_succ]
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact hS _ _
  have hJ : ContDiffAt ℝ 1 J x :=
    (contDiffAt_pi.mpr (fun a => contDiffAt_pi.mpr (hG a))).prodMk
      (contDiffAt_pi.mpr (fun a => contDiffAt_pi.mpr (hF a)))
  let D : Set (OtherEndNativeArray × OtherEndNativeArray) := {q | (Matrix.of q.1 : FourMatrix).det < 0}
  have hOpen : IsOpen D := by
    apply isOpen_lt _ continuous_const
    change Continuous (fun q : OtherEndNativeArray × OtherEndNativeArray => (Matrix.of q.1 : FourMatrix).det)
    simp only [Matrix.det_apply']
    fun_prop
  have hFn := (other_end_actual_native_raised_time_row_smooth_on_lorentz_matrices s dual i).contDiffAt
    (hOpen.mem_nhds hNeg)
  have hFn₁ : ContDiffAt ℝ 1 (otherEndNativeRaisedTimeRow s dual i) (J x) := hFn.of_le (by simp)
  exact hFn₁.comp x hJ

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_native_raised_time_row_is_C1_far
