import C30RSeatSpin.OriginalPhysicalTheSameOrbitEndRosterAndLiteralDoubleChartsProduceTheCompleteNativeHeightBookR3

/-! The growing Dirac seed reads the native depth and the proper
height in the same unshifted ADM coordinates. The exact upper and
lower written tail directions from the original harmonic chart give
the eventual ray identity and the chart-inverse input. No separately
chosen radius, far angular labels, or rescaled seed appears. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Tod4 SpinClifford SpinEnd
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

universe u v w
variable {M : Type u} {I : Type v} {Y : Type w}
  [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I] [TopologicalSpace Y]

private theorem actual_spin_native_height_profile_never_exceeds_its_original_log_coordinate
    (a s : ℝ) (ap : 0≤a) : actualSpinNativeSmoothCutHeightProfile a s≤s := by
  unfold actualSpinNativeSmoothCutHeightProfile
  have h : a*Real.smoothTransition (s-a-1)≤a := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (s-a-1)) ap
  linarith only [h]

theorem actual_spin_the_same_ADM_chart_and_its_own_log_end_pay_both_exact_growing_radius_rows
    (D : ActualSpinEndHeightCover M I) (A : ActualSpatialMetricAtlas M) (i : I) (p : M)
    (C : ActualTopologicalProductCollar M Y) (a R : ℝ) (a₀ : 0≤a)
    (tail : D.tail i=(actualSpinTrueOpenTailAbovePhysicalHeight C a : Set M))
    (depth : D.depth i=actualSpinNativeSmoothCutHeightProfile a ∘ actualSpinRawOriginalCollarClock C)
    (read : ∀x (hx : x∈C.U),x∈(A.chart p).source ∧ (C.coordinates ⟨x,hx⟩).2.val=Real.log ‖A.chart p x‖)
    (back : ∀y : SpaceModel,R≤‖y‖→y∈(A.chart p).target ∧ (A.chart p).symm y∈C.U) :
    let L := max R (Real.exp (a+3))
    D.tail i⊆(A.chart p).source ∧
    (∀ᶠx in D.markedEndFilter i,‖A.chart p x‖=Real.exp (D.height x)) ∧
    ∀y : SpaceModel,L≤‖y‖→y∈(A.chart p).target ∧ (A.chart p).symm y∈D.tail i ∧
      D.depth i ((A.chart p).symm y)=Real.log ‖y‖ := by
  intro L
  have inC (x : M) (hx : x∈D.tail i) :
      ∃h : x∈(C.U:Set M),a<(C.coordinates ⟨x,h⟩).2.val :=
    (actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate C a x).mp (tail ▸ hx)
  have raw (x : M) (hx : x∈C.U) : actualSpinRawOriginalCollarClock C x=Real.log ‖A.chart p x‖ :=
    (actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate _ _ hx).trans (read x hx).2
  refine ⟨fun x hx=>(read x (inC x hx).choose).1,?_,?_⟩
  · apply (D.eventually_on_same_marked_end i _).2
    refine ⟨a+3,fun x xt h=>?_⟩
    let r := ‖A.chart p x‖
    have d_le : D.depth i x≤Real.log r := by
      rw [depth,Function.comp_apply,raw x (inC x xt).choose]
      exact actual_spin_native_height_profile_never_exceeds_its_original_log_coordinate a _ a₀
    have lr : a+3≤Real.log r := h.trans d_le
    have rp : 0<r := by
      by_contra nr
      have rz : r=0 := le_antisymm (le_of_not_gt nr) (norm_nonneg _)
      rw [rz,Real.log_zero] at lr
      linarith only [lr,a₀]
    have rd : D.depth i x=Real.log r := by
      rw [depth,Function.comp_apply,raw x (inC x xt).choose,
        (actual_spin_native_cut_height_profile_is_smooth_and_keeps_both_its_original_cut_and_unshifted_tail a).2.2 _
          ((show a+2≤a+3 by linarith).trans lr)]
    have big : 2≤D.depth i x := (by linarith only [a₀] : 2≤a+3).trans h
    have H : D.height x=Real.log r := by
      rw [D.height_on_end i xt,actual_spin_depth_profile_far _ big,rd]
    change r=Real.exp (D.height x)
    rw [H,Real.exp_log rp]
  · intro y hy
    obtain ⟨yt,yc⟩:=back y ((le_max_left R (Real.exp (a+3))).trans hy)
    let x := (A.chart p).symm y
    have row : A.chart p x=y := (A.chart p).right_inv yt
    have deep : a+3≤Real.log ‖y‖ := by
      have H := Real.log_le_log (Real.exp_pos (a+3)) ((le_max_right R (Real.exp (a+3))).trans hy)
      rwa [Real.log_exp] at H
    have orig : (C.coordinates ⟨x,yc⟩).2.val=Real.log ‖y‖ := by rw [(read x yc).2,row]
    have xTail : x∈D.tail i := tail.symm ▸
      (actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate C a x).mpr
        ⟨yc,by rw [orig];exact (show a<a+3 from by linarith).trans_le deep⟩
    refine ⟨yt,xTail,?_⟩
    change D.depth i x=Real.log ‖y‖
    rw [depth,Function.comp_apply,raw x yc,row]
    exact (actual_spin_native_cut_height_profile_is_smooth_and_keeps_both_its_original_cut_and_unshifted_tail a).2.2 _
      ((show a+2≤a+3 by linarith).trans deep)

#print axioms actual_spin_the_same_ADM_chart_and_its_own_log_end_pay_both_exact_growing_radius_rows
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
