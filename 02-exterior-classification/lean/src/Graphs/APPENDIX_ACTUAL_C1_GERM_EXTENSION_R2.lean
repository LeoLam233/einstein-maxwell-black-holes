import TOD4_HORIZONTAL_CONTACT_ACTUAL_COMPACT_LOCALIZATION_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_H2_PHYSICAL_LINEAR_FAMILY_R2
import TOD4_SCHAUDER_NEWTON_ACTUAL_ENERGY_TRANSFER_R2

/-! A true C¹ derivative graph is extended outside the
physical neighborhood only to run real difference quotients.
The original graph and all its first jets are unchanged
at every point of the entire closed test ball. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_C1_compact_extension_on_germ
    (z : SpaceModel) (s R : ℝ) (hs : 0<s) (sR : s<R) (u : SpaceModel→ℝ)
    (uC : ContDiffOn ℝ 1 u (ball z R)) :
    ∃ U : SpaceModel→ℝ,ContDiff ℝ 1 U ∧ HasCompactSupport U ∧
      (∃ L : NNReal,LipschitzWith L U) ∧ ∃ C≥0,(∀ x,|U x|≤C) ∧
      ∀ x∈closedBall z s,U=ᶠ[𝓝 x] u := by
  let a := (s+R)/2
  have sa : s<a := by dsimp only [a]; linarith only [sR]
  have aR : a<R := by dsimp only [a]; linarith only [sR]
  let b : ContDiffBump z := ⟨a,(a+R)/2,hs.trans sa,by linarith only [aR]⟩
  let U := fun x=>b x*u x
  have bS : tsupport (b : SpaceModel→ℝ)⊆ball z R := by
    rw [b.tsupport_eq]
    exact closedBall_subset_ball (by change (a+R)/2<R; linarith only [aR])
  have Uc : ContDiff ℝ 1 U := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x∈ball z R
    · exact b.contDiff.contDiffAt.mul (uC.contDiffAt (isOpen_ball.mem_nhds hx))
    · have hx' : x∉tsupport (b : SpaceModel→ℝ) := fun h=>hx (bS h)
      have eq : U=ᶠ[𝓝 x] fun _=>(0:ℝ) :=
        ((isClosed_tsupport (b : SpaceModel→ℝ)).isOpen_compl.eventually_mem hx').mono
          (fun y hy=>by change b y*u y=0; rw [image_eq_zero_of_notMem_tsupport hy,zero_mul])
      exact contDiffAt_const.congr_of_eventuallyEq eq
  have Uk : HasCompactSupport U := b.hasCompactSupport.mul_right
  obtain ⟨L,hL⟩ := graphActual_compactSmooth_global_lipschitz U Uc Uk
  obtain ⟨C,hC,CB⟩ := actualGraph_compact_smooth_real_bound U Uc.continuous Uk
  refine ⟨U,Uc,Uk,⟨L,hL⟩,C,hC,CB,?_⟩
  intro x hx
  have X : x∈ball z a := closedBall_subset_ball sa hx
  exact (isOpen_ball.eventually_mem X).mono (fun y hy=>by
    change b y*u y=u y
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hy),one_mul])

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_C1_compact_extension_on_germ
