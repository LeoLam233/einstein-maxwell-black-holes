import TOD4_TOD5_S1_ACTUAL_THE_TRUE_COMPACT_TRANSVERSE_BASE_PAYS_A_FINITE_SMOOTH_SUBORDINATE_PARTITION_ON_AN_OPEN_BUFFER_R3

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff BigOperators
noncomputable section

/-- A local smoothed height need only extend on the actual open
support of its subordinate partition weight. Their finite weighted
sum is still a smooth global height on the common open base. -/
theorem actualS1_finite_subordinate_local_native_heights_glue_smoothly_on_their_actual_open_base
    {Q I : Type*} [TopologicalSpace Q] [ChartedSpace SpaceModel Q] [IsManifold CutModel ∞ Q]
    (S : Finset I) (χ u : I→Q→ℝ) (O : Set Q) (Oo : IsOpen O)
    (χS : ∀ i∈S,ContMDiffOn CutModel RModel ∞ (χ i) O)
    (uS : ∀ i∈S,∀ x∈O,x∈tsupport (χ i)→ContMDiffAt CutModel RModel ∞ (u i) x) :
    ContMDiffOn CutModel RModel ∞ (fun x=>∑ i∈S,χ i x*u i x) O := by
  classical
  have termSmooth (i : I) (_hi : i∈S) :
      ContMDiffOn CutModel RModel ∞ (fun x=>χ i x*u i x) O := by
    intro x X
    by_cases B : x∈tsupport (χ i)
    · exact (((χS i _hi).contMDiffAt (Oo.mem_nhds X)).mul (uS i _hi x X B)).contMDiffWithinAt
    · have zero : (fun x=>χ i x*u i x)=ᶠ[𝓝 x](fun _=>(0:ℝ)) := by
        filter_upwards [(isClosed_tsupport (χ i)).isOpen_compl.eventually_mem B] with y Y
        have z : χ i y=0 := by
          by_contra n
          exact Y (subset_closure (show y∈support (χ i) from n))
        simp [z]
      have c₀ : ContMDiffAt CutModel RModel ∞ (fun _ : Q=>(0:ℝ)) x := contMDiff_const.contMDiffAt
      exact (c₀.congr_of_eventuallyEq zero).contMDiffWithinAt
  have smooth (J : Finset I) (JSub : J⊆S) :
      ContMDiffOn CutModel RModel ∞ (fun x=>∑ i∈J,χ i x*u i x) O := by
    induction J using Finset.induction_on with
    | empty =>
        simpa only [Finset.sum_empty] using
          (contMDiff_const : ContMDiff CutModel RModel ∞ (fun _ : Q=>(0:ℝ))).contMDiffOn (s:=O)
    | @insert i J n ih =>
        simp only [Finset.sum_insert n]
        exact (termSmooth i (JSub (Finset.mem_insert_self _ _))).add
          (ih (fun j Jj=>JSub (Finset.mem_insert_of_mem Jj)))
  exact smooth S (fun _ I=>I)

/-- Normalized nonnegative weights preserve the uniform height
error when it is known only on the active supports. In particular
an unchanged annulus is still unchanged when the error vanishes. -/
theorem actualS1_finite_subordinate_height_gluing_preserves_the_same_uniform_height_error_and_fixed_annulus
    {Q I : Type*} [TopologicalSpace Q]
    (S : Finset I) (χ u : I→Q→ℝ) (q : Q) (h δ : ℝ)
    (mass : ∑ i∈S,χ i q=1) (pos : ∀ i∈S,0≤χ i q)
    (err : ∀ i∈S,q∈tsupport (χ i)→|u i q-h|≤δ) :
    |(∑ i∈S,χ i q*u i q)-h|≤δ := by
  have eq : (∑ i∈S,χ i q*u i q)-h=∑ i∈S,χ i q*(u i q-h) := by
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,mass,one_mul]
  rw [eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i∈S,χ i q*δ := by
      apply Finset.sum_le_sum
      intro i I
      by_cases X : q∈tsupport (χ i)
      · rw [abs_mul,abs_of_nonneg (pos i I)]
        exact mul_le_mul_of_nonneg_left (err i I X) (pos i I)
      · have n : χ i q=0 := by by_contra n; exact X (subset_closure (show q∈support (χ i) from n))
        simp [n]
    _=δ := by rw [←Finset.sum_mul,mass,one_mul]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_finite_subordinate_local_native_heights_glue_smoothly_on_their_actual_open_base
#print axioms EMClassification.Tod4.actualS1_finite_subordinate_height_gluing_preserves_the_same_uniform_height_error_and_fixed_annulus
