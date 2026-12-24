import TOD4_TOD5_S1_ACTUAL_LOCAL_SMOOTH_INWARD_VECTOR_HAS_ITS_OWN_TRUE_FLOW_BOX
import TOD4_S1_ACTUAL_TEMPORAL_LOCAL_FLOW_TRIANGLE_SAME_FIELD_R3
import Mathlib.Analysis.Calculus.BumpFunction.Basic

open Set Filter Function Metric Topology
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- A genuine smooth native inward germ has an exact globally
smooth cutoff extension on one smaller room. Its original unit
vector and its actual values near the launch point are unchanged. -/
theorem actualS1_same_local_inward_native_germ_has_global_smooth_cutoff_extension
    (A : SpaceTimeModel→SpaceTimeModel) (z : SpaceTimeModel) (U : Set SpaceTimeModel)
    (Uo : IsOpen U) (zU : z∈U) (S : ContDiffOn ℝ ∞ A U) :
    ∃ F : SpaceTimeModel→SpaceTimeModel,ContDiff ℝ ∞ F ∧ F=ᶠ[𝓝 z] A := by
  have h : ∀ᶠ x in 𝓝 z,ContDiffAt ℝ ∞ A x :=
    (Uo.eventually_mem zU).mono (fun x X=>S.contDiffAt (Uo.mem_nhds X))
  obtain ⟨r,r0,B⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let b : ContDiffBump z := ⟨r/2,r,half_pos r0,half_lt_self r0⟩
  let F := fun x=>b x • A x
  have fs : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases X : x∈closedBall z r
    · exact b.contDiff.contDiffAt.smul (B X)
    · apply (contDiffAt_const (c:=(0:SpaceTimeModel))).congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.eventually_mem X] with y Y
      have D : b.rOut≤dist y z := le_of_lt (lt_of_not_ge fun E=>Y (mem_closedBall.mpr E))
      change b y • A y=0
      rw [b.zero_of_le_dist D,zero_smul]
  refine ⟨F,fs,?_⟩
  filter_upwards [closedBall_mem_nhds z b.rIn_pos] with x X
  change b x • A x=A x
  rw [b.one_of_mem_closedBall X,one_smul]

/-- Local reversal is the signed time of the very same smooth
IVP. In particular the simultaneous base/time inverse is smooth
on the receiving box; one need not assume a separate inverse map. -/
theorem actualS1_smooth_inward_motion_has_its_own_true_smooth_signed_reverse_box
    (F : SpaceTimeModel→SpaceTimeModel) (FS : ContDiff ℝ ∞ F) (q : SpaceTimeModel) :
    ∃ (Φ : SpaceTimeModel×ℝ→SpaceTimeModel) (O : Set SpaceTimeModel) (ε : ℝ),
      IsOpen O ∧ q∈O ∧ 0<ε ∧
      ContDiffOn ℝ ∞ Φ (O×ˢIoo (-ε) ε) ∧
      (∀ x∈O,Φ (x,0)=x) ∧
      (∀ x∈O,∀ s∈Ioo (-ε) ε,HasDerivAt (fun t=>Φ (x,t)) (F (Φ (x,s))) s) ∧
      ∀ x∈O,∀ s∈Ioo (-ε) ε,Φ (x,s)∈O→Φ (Φ (x,s),-s)=x := by
  obtain ⟨U,τ,Φ,W,Uo,qU,τ0,Z,J,Wo,qW,WU,WS⟩ :=
    actualS1_smooth_native_inward_direction_field_owns_its_true_local_flow F FS q
  obtain ⟨δ,δ0,A⟩ := Metric.nhds_basis_ball.mem_iff.mp (Wo.mem_nhds qW)
  let ε := min (δ/2) (τ/4)
  have ε0 : 0<ε := lt_min (half_pos δ0) (by positivity)
  let O := ball q (δ/2)
  have keep (x : SpaceTimeModel) (X : x∈O) (s : ℝ) (S : s∈Ioo (-ε) ε) : (x,s)∈W := by
    apply A
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_lt]
    have a := (mem_ball.mp X).trans (half_lt_self δ0)
    have E : ε≤δ/2 := min_le_left _ _
    exact ⟨a,by linarith only [S.1,E,δ0],by linarith only [S.2,E,δ0]⟩
  have OU : O⊆U := fun x X=>(WU (keep x X 0 ⟨neg_lt_zero.mpr ε0,ε0⟩)).1
  have sτ (s : ℝ) (S : s∈Ioo (-(3*ε)) (3*ε)) : s∈Ioo (-τ) τ := by
    have E : ε≤τ/4 := min_le_right _ _
    exact ⟨by linarith only [S.1,E,τ0],by linarith only [S.2,E,τ0]⟩
  refine ⟨Φ,O,ε,isOpen_ball,mem_ball_self (half_pos δ0),ε0,WS.mono (fun _ T=>keep _ T.1 _ T.2),
    fun x X=>Z x (OU X),?_ ,?_⟩
  · intro x X s S
    exact J x (OU X) s ((WU (keep x X s S)).2)
  · intro x X s S Y
    have T := actualS1_true_local_temporal_arcs_have_same_triangle F univ U isOpen_univ
      (FS.of_le (by simp)).contDiffOn ε ε0 Φ Z
      (fun y Y t T=>⟨mem_univ _,J y Y t (sτ t T)⟩)
      x (OU X) (Φ (x,s)) (OU Y) s ⟨S.1.le,S.2.le⟩ rfl (-s)
      ⟨by linarith only [S.2],by linarith only [S.1]⟩
    rwa [add_neg_cancel,Z x (OU X)] at T

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_local_inward_native_germ_has_global_smooth_cutoff_extension
#print axioms EMClassification.Tod4.actualS1_smooth_inward_motion_has_its_own_true_smooth_signed_reverse_box
