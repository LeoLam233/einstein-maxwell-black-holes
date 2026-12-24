import TOD4_GRAPH_APPENDIX_ACTUAL_C1_COMPACT_TEST_R3

/-! C¹ scalar coefficient times the same H¹ field on the smaller
original physical ball. Derived from admission of real compact
C¹ tests, rather than a new distributional premise. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

set_option maxHeartbeats 1400000 in
theorem actualGraph_actual_C1_multiplier_on_smaller_ball
    (z : SpaceModel) (r R : ℝ) (hr : r<R) (u w a : SpaceModel→ℝ) (i : Ix3)
    (uI : IntegrableOn u (closedBall z R) volume)
    (wI : IntegrableOn w (closedBall z R) volume)
    (aC : ContDiffOn ℝ 1 a (ball z R))
    (weak : TestedWeakDerivative volume ⟨ball z R,isOpen_ball⟩ (endUnitAxis i) u w) :
    TestedWeakDerivative volume ⟨ball z r,isOpen_ball⟩ (endUnitAxis i)
      (fun x=>a x*u x) (fun x=>chartDirectional (endUnitAxis i) a x*u x+a x*w x) := by
  intro p hp
  let Ω : Opens SpaceModel := ⟨ball z r,isOpen_ball⟩
  let O := ball z R
  let e := endUnitAxis i
  let θ := fun x=>p x*a x
  have hO : IsOpen O := isOpen_ball
  have inc : (Ω : Set SpaceModel)⊆O := ball_subset_ball hr.le
  have S : tsupport θ⊆tsupport p := by
    apply closure_minimal _ (isClosed_tsupport p)
    intro x hs
    by_contra hx
    exact hs (by dsimp only [θ]; rw [image_eq_zero_of_notMem_tsupport hx,zero_mul])
  have θC : ContDiff ℝ 1 θ := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x∈O
    · exact ((hp.1.of_le (show (1:WithTop ENat)≤∞ by simp)).contDiffAt.mul
        (aC.contDiffAt (hO.mem_nhds hx)))
    · have q : x∉tsupport θ := fun hm=>hx (inc (hp.2.2 (S hm)))
      have eq : θ=ᶠ[𝓝 x] fun _=>(0:ℝ) :=
        ((isClosed_tsupport θ).isOpen_compl.eventually_mem q).mono
          (fun y hy=>image_eq_zero_of_notMem_tsupport hy)
      exact contDiffAt_const.congr_of_eventuallyEq eq
  have A := actualGraph_actual_tested_derivative_C1_compact z r R hr u w i uI wI weak θ θC hp.2.1.mul_right
    (S.trans (hp.2.2.trans ball_subset_closedBall))
  have D (x : SpaceModel) :
      chartDirectional e θ x*u x=chartDirectional e p x*(a x*u x)+p x*(chartDirectional e a x*u x) := by
    by_cases hx : x∈O
    · have u' := hp.1.differentiable (by simp) x
      have a' := (aC.differentiableOn (by simp) x hx).differentiableAt (hO.mem_nhds hx)
      unfold chartDirectional
      rw [show θ=p*a by rfl,fderiv_mul u' a']
      simp only [add_apply,smul_apply,smul_eq_mul]
      ring
    · have p₀ : x∉tsupport p := fun h=>hx (inc (hp.2.2 h))
      have q₀ : x∉tsupport θ := fun h=>p₀ (S h)
      rw [chartDirectional,chartDirectional,fderiv_of_notMem_tsupport ℝ q₀,
        fderiv_of_notMem_tsupport ℝ p₀,image_eq_zero_of_notMem_tsupport p₀]
      simp
  have lu : LocallyIntegrableOn u Ω (volume : Measure SpaceModel) :=
    (uI.mono_set (inc.trans ball_subset_closedBall)).locallyIntegrableOn
  have lw : LocallyIntegrableOn w Ω (volume : Measure SpaceModel) :=
    (wI.mono_set (inc.trans ball_subset_closedBall)).locallyIntegrableOn
  have a0 : ContinuousOn a Ω := aC.continuousOn.mono inc
  have d0 : ContinuousOn (chartDirectional e a) Ω :=
    ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp_continuousOn
      (aC.continuousOn_fderiv_of_isOpen hO (by norm_num))).mono inc
  have Q := Ω.isOpen.isLocallyClosed
  have I₁ := (hp.directional e).integrable_mul (lu.continuousOn_mul a0 Q)
  have I₂ := hp.integrable_mul (lu.continuousOn_mul d0 Q)
  have I₃ := hp.integrable_mul (lw.continuousOn_mul a0 Q)
  change (∫ x,θ x*w x)=-(∫ x,chartDirectional e θ x*u x) at A
  simp_rw [D] at A
  rw [integral_add I₁ I₂] at A
  change (∫ x,(p x*a x)*w x)=-((∫ x,chartDirectional e p x*(a x*u x))+
    (∫ x,p x*(chartDirectional e a x*u x))) at A
  simp_rw [mul_assoc] at A
  change (∫ x,p x*(chartDirectional e a x*u x+a x*w x))=-(∫ x,chartDirectional e p x*(a x*u x))
  simp_rw [mul_add]
  rw [integral_add I₂ I₃]
  linarith only [A]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_actual_C1_multiplier_on_smaller_ball
