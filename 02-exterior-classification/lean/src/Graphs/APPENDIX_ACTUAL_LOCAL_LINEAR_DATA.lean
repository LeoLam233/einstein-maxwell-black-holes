import TOD4_GRAPH_APPENDIX_ACTUAL_ORIGINAL_OSCILLATION_STEP_R5
import TOD4_GRAPH_APPENDIX_ACTUAL_HOLDER_ITERATION_R4
import TOD4_GRAPH_APPENDIX_ACTUAL_DILATION_AE_R2
/-! Common inner Hölder constants for the true linear quotient
family. Source, drift and ellipticity are transported from the
same original box rather than assigned anew at each radius. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

structure ActualGraphLocalLinearWeakData
    (w : SpaceModel→ℝ) (U : Set SpaceModel) (ell0 B : ℝ) where
  A : SpaceModel→Ix3→Ix3→ℝ
  P : SpaceModel→Ix3→ℝ
  c : SpaceModel→Ix3→ℝ
  Q : SpaceModel→ℝ
  mA : ∀ i j,Measurable (fun y=>A y i j)
  mP : ∀ i,Measurable (fun y=>P y i)
  mc : ∀ i,Measurable (fun y=>c y i)
  mQ : Measurable Q
  coefficients : ∀ᵐ y ∂(volume : Measure SpaceModel),y∈U →
    (∀ i j,|A y i j|≤B) ∧ (∀ i,|P y i|≤B) ∧ (∀ i,|c y i|≤B) ∧ |Q y|≤B ∧
    ∀ a : SpaceModel,ell0*‖a‖^2≤∑ i : Ix3,(∑ j : Ix3,A y i j*a j)*a i
  weak : ∀ φ : SpaceModel→ℝ,∀ C' : NNReal,LipschitzWith C' φ → tsupport φ⊆U →
    (∫ x,actualGraphInhomogeneousIntegrand A P c Q w φ x)=0

theorem actualGraph_uniform_local_linear_holder
    (ell0 B L R : ℝ) (hell0 : 0<ell0) (hB : 0≤B) (hL : 0≤L) (hR : 0<R) (hR₁ : R≤1) :
    ∃ α C : ℝ,0<α ∧ α<1 ∧ 0≤C ∧
    ∀ (w : SpaceModel→ℝ) (M : NNReal) (z : SpaceModel) (U : Set SpaceModel),
    LipschitzWith M w → (∀ x,|w x|≤L) → closedBall z (2*R)⊆U →
    ActualGraphLocalLinearWeakData w U ell0 B →
    ∀ x∈ball z (R/2),∀ y∈ball z (R/2),|w y-w x|≤C*‖y-x‖^α := by
  obtain ⟨η,hη,hη₁,step⟩ := actualGraph_original_inhomogeneous_oscillation_step hell0 hB hB hB hB
  obtain ⟨α,C,hα,hα₁,hC,rate⟩ := actualGraph_oscillation_nested_intervals_uniform_holder
    R (-L) L η hR (by linarith only [hL]) hη hη₁
  refine ⟨α,C,hα,hα₁,hC,?_⟩
  intro w M z U hw hval inside P x hx y hy
  have close : y∈ball x R := by
    have H := dist_triangle y z x
    rw [dist_comm z x] at H
    exact H.trans_lt (by
      have h₁ : dist x z<R/2 := hx
      have h₂ : dist y z<R/2 := hy
      linarith only [h₁,h₂])
  apply rate w x (fun a _=>abs_le.mp (hval a)) _ y close
  intro r hr hrR l S hl field
  have cover : closedBall x r⊆U := by
    intro a ha
    apply inside
    have H := dist_triangle a x z
    have aR : dist a x≤r := ha
    have xR : dist x z<R/2 := hx
    have J : dist a z≤2*R := by linarith only [H,aR,xR,hrR,hR]
    exact J
  have dom (a : SpaceModel) (ha : a∈closedBall (0:SpaceModel) (2*(1/4:ℝ))) :
      actualGraphDilate x r a∈U := by
    apply cover
    have hA : ‖a‖≤1 := by
      have H : ‖a‖≤2*(1/4:ℝ) := by simpa only [mem_closedBall,dist_zero_right] using ha
      linarith only [H]
    rw [mem_closedBall,dist_eq_norm,actualGraphDilate,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left hA hr.le).trans_eq (mul_one _)
  have bound : ∀ᵐ a ∂ActualGraphOscMeasure (1/4),
      (∀ i j,|P.A (actualGraphDilate x r a) i j|≤B) ∧
      (∀ i,|P.P (actualGraphDilate x r a) i|≤B) ∧
      (∀ i,|P.c (actualGraphDilate x r a) i|≤B) ∧ |P.Q (actualGraphDilate x r a)|≤B ∧
      ∀ b : SpaceModel,ell0*‖b‖^2≤∑ i : Ix3,(∑ j : Ix3,P.A (actualGraphDilate x r a) i j*b j)*b i := by
    have ae' := actualGraph_dilation_ae x hr _ P.coefficients
    filter_upwards [ae_restrict_of_ae ae',ae_restrict_mem measurableSet_closedBall] with a h hA
    exact h (dom a hA)
  exact step P.A P.P P.c P.Q w M x l S r hw hl hr (hrR.trans hR₁) field P.mA P.mP P.mc P.mQ
    (fun φ M hφ hS=>P.weak φ M hφ (hS.trans ((closedBall_subset_closedBall (by linarith only [hr])).trans cover)))
    (bound.mono (fun a h=>h.1)) (bound.mono (fun a h=>h.2.1))
    (bound.mono (fun a h=>h.2.2.1)) (bound.mono (fun a h=>h.2.2.2.1))
    (bound.mono (fun a h=>h.2.2.2.2))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_uniform_local_linear_holder
