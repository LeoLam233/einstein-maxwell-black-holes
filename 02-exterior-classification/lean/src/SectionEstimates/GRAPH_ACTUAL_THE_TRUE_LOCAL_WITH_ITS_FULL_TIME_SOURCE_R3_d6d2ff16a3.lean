import TOD4_GRAPH_ACTUAL_ODD_FACE_WEAK_PASS_R7
import TOD4_GRAPH_ACTUAL_OUTER_REFLECTED_TEST_ONE_COPY

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 3300000 in
/-- Passage to the same local weak equation with its genuine
nonstationary source requires convergence of the true flux
and source, not any convergence of second derivatives. A fixed
compact smooth test pairs only with the actual original
values on its own support. -/
theorem actualGraph_same_local_weak_equation_survives_the_true_exhaustion_flux_and_time_source_limit
    (Ω : Opens SpaceModel) (M : ℝ) (_M₀ : 0≤M)
    (F : ℕ→SpaceModel→Ix3→ℝ) (G : ℕ→SpaceModel→ℝ)
    (f : SpaceModel→Ix3→ℝ) (g : SpaceModel→ℝ)
    (Fm : ∀ n i,AEStronglyMeasurable (fun x=>F n x i) ((volume : Measure SpaceModel).restrict Ω))
    (Gm : ∀ n,AEStronglyMeasurable (G n) ((volume : Measure SpaceModel).restrict Ω))
    (FB : ∀ n x,x∈Ω→∀ i,|F n x i|≤M)
    (GB : ∀ n x,x∈Ω→|G n x|≤M)
    (fl : ∀ x∈Ω,∀ i,Tendsto (fun n=>F n x i) atTop (𝓝 (f x i)))
    (gl : ∀ x∈Ω,Tendsto (fun n=>G n x) atTop (𝓝 (g x)))
    (old : ∀ n,∀ ψ : SpaceModel→ℝ,SmoothLocalTest Ω ψ→
      (∫ x,stationaryGraphWeakIntegrand (F n) (G n) ψ x)=0) :
    ∀ ψ : SpaceModel→ℝ,SmoothLocalTest Ω ψ→
      (∫ x,stationaryGraphWeakIntegrand f g ψ x)=0 := by
  intro ψ Hψ
  let μ := (volume : Measure SpaceModel).restrict Ω
  let d (i : Ix3) := chartDirectional (endUnitAxis i) ψ
  let e (x : SpaceModel) := (∑ i : Ix3,M*|d i x|)+M*|ψ x|
  have dC (i : Ix3) : Continuous (d i) :=
    ((Hψ.1.fderiv_right (m:=0) (by norm_num)).continuous.clm_apply continuous_const)
  have dS (i : Ix3) : tsupport (d i)⊆tsupport ψ := tsupport_fderiv_apply_subset ℝ (endUnitAxis i)
  have dI (i : Ix3) : Integrable (d i) volume :=
    (dC i).integrable_of_hasCompactSupport (Hψ.2.1.of_isClosed_subset (isClosed_tsupport _) (dS i))
  have ψI : Integrable ψ volume := Hψ.1.continuous.integrable_of_hasCompactSupport Hψ.2.1
  have eI : Integrable e μ :=
    ((integrable_finsetSum _ (fun i _=>(dI i).abs.const_mul M)).add (ψI.abs.const_mul M)).restrict
  let W (n : ℕ) := stationaryGraphWeakIntegrand (F n) (G n) ψ
  let w := stationaryGraphWeakIntegrand f g ψ
  have Wm (n : ℕ) : AEStronglyMeasurable (W n) μ := by
    have S : AEStronglyMeasurable (fun x=>∑ i : Ix3,F n x i*d i x) μ := by
      convert Finset.aestronglyMeasurable_sum (Finset.univ : Finset Ix3)
        (fun i _=>(Fm n i).mul (dC i).measurable.aestronglyMeasurable) using 1
      funext x
      rw [Finset.sum_apply]
      rfl
    exact S.add ((Gm n).mul Hψ.1.continuous.measurable.aestronglyMeasurable)
  have bound (n : ℕ) : ∀ᵐ x ∂μ,‖W n x‖≤e x := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x X
    have H (i : Ix3) : |F n x i*d i x|≤M*|d i x| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (FB n x X i) (abs_nonneg _)
    have q : |G n x*ψ x|≤M*|ψ x| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (GB n x X) (abs_nonneg _)
    change |(∑ i : Ix3,F n x i*d i x)+G n x*ψ x|≤e x
    exact (abs_add_le _ _).trans (add_le_add
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _=>H i))) q)
  have pt : ∀ᵐ x ∂μ,Tendsto (fun n=>W n x) atTop (𝓝 (w x)) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x X
    exact (tendsto_finsetSum _ (fun i _=>(fl x X i).mul_const (d i x))).add
      ((gl x X).mul_const (ψ x))
  have outside (A : SpaceModel→Ix3→ℝ) (B : SpaceModel→ℝ) :
      ∀ x : SpaceModel,x∉(Ω : Set SpaceModel)→stationaryGraphWeakIntegrand A B ψ x=0 := by
    intro x X
    have n : x∉tsupport ψ := fun Z=>X (Hψ.2.2 Z)
    have q (i : Ix3) : d i x=0 := image_eq_zero_of_notMem_tsupport (fun Z=>n (dS i Z))
    change (∑ i : Ix3,A x i*d i x)+B x*ψ x=0
    simp only [q,mul_zero,Finset.sum_const_zero,image_eq_zero_of_notMem_tsupport n,add_zero]
  have Wzero (n : ℕ) : (∫ x,W n x ∂μ)=0 :=
    (setIntegral_eq_integral_of_ae_compl_eq_zero (Filter.Eventually.of_forall (outside (F n) (G n)))).trans (old n ψ Hψ)
  have t := tendsto_integral_of_dominated_convergence e Wm eI bound pt
  have eq : (fun n=>∫ x,W n x ∂μ)=(fun _ : ℕ=>0) := funext Wzero
  rw [eq] at t
  have zero : (∫ x,w x ∂μ)=0 := tendsto_nhds_unique t tendsto_const_nhds
  exact (setIntegral_eq_integral_of_ae_compl_eq_zero (Filter.Eventually.of_forall (outside f g))).symm.trans zero

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_same_local_weak_equation_survives_the_true_exhaustion_flux_and_time_source_limit
