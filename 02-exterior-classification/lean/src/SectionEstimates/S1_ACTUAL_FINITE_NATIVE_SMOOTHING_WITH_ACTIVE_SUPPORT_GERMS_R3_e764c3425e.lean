import TOD4_S1_ACTUAL_FINITE_PARTITION_STRICT_CONORMAL_R2
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_COMPACT_TRANSVERSE_BASE_PAYS_A_FINITE_SMOOTH_SUBORDINATE_PARTITION_ON_AN_OPEN_BUFFER_R3

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology BigOperators
noncomputable section

/-- A finite family of inactive weight germs vanishes on one
common open neighborhood, not merely at the central point. -/
theorem actualS1_finitely_many_inactive_chart_weights_are_all_zero_in_one_germ
    {I : Type*} (S : Finset I) (χ : I→SpaceModel→ℝ) (x : SpaceModel) :
    ∀ᶠ y in 𝓝 x,∀ i∈S,x∉tsupport (χ i)→χ i y=0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S n ih =>
      have I : ∀ᶠ y in 𝓝 x,x∉tsupport (χ i)→χ i y=0 := by
        by_cases X : x∈tsupport (χ i)
        · exact Eventually.of_forall (fun _ N=>(N X).elim)
        · filter_upwards [(isClosed_tsupport (χ i)).isOpen_compl.eventually_mem X] with y Y
          intro _
          by_contra N
          exact Y (subset_closure (show y∈support (χ i) from N))
      filter_upwards [I,ih] with y I' H
      intro j J X
      rcases Finset.mem_insert.mp J with rfl|J
      · exact I' X
      · exact H j J X

set_option maxHeartbeats 1700000 in
/-- For finite smooth gluing, an approximant and its spacelike price
are needed only where its actual weight has support. The inactive
charts do not contribute even a first derivative, so there is no
unproved derivative claim about any extension beyond a chart. -/
theorem actualS1_finite_smoothing_conormal_is_strict_from_only_the_true_subordinate_chart_support_germs
    {I : Type*} (S : Finset I) (χ u : I→SpaceModel→ℝ)
    (x v : SpaceModel) (t h c δ K : ℝ)
    (mass : (fun y=>∑ i∈S,χ i y)=ᶠ[𝓝 x](fun _=>(1:ℝ)))
    (pos : ∀ i∈S,0≤χ i x)
    (pD : ∀ i∈S,x∈tsupport (χ i)→DifferentiableAt ℝ (χ i) x)
    (uD : ∀ i∈S,x∈tsupport (χ i)→DifferentiableAt ℝ (u i) x)
    (margin : ∀ i∈S,x∈tsupport (χ i)→c≤t-fderiv ℝ (u i) x v)
    (err : ∀ i∈S,x∈tsupport (χ i)→|u i x-h|≤δ) (δ₀ : 0≤δ)
    (pBound : (∑ i∈S,|fderiv ℝ (χ i) x v|)≤K) :
    c-δ*K≤t-fderiv ℝ (fun y=>∑ i∈S,χ i y*u i y) x v := by
  classical
  let A := S.filter (fun i=>x∈tsupport (χ i))
  have ac : ∀ i∈A,i∈S∧x∈tsupport (χ i) := fun _ I=>Finset.mem_filter.mp I
  have off := actualS1_finitely_many_inactive_chart_weights_are_all_zero_in_one_germ S χ x
  have active (g : I→SpaceModel→ℝ) :
      (fun y=>∑ i∈A,χ i y*g i y)=ᶠ[𝓝 x](fun y=>∑ i∈S,χ i y*g i y) := by
    filter_upwards [off] with y N
    dsimp [A]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i I
    by_cases X : x∈tsupport (χ i)
    · simp [X]
    · simp [X,N i I X]
  have mA : (fun y=>∑ i∈A,χ i y)=ᶠ[𝓝 x](fun _=>(1:ℝ)) := by
    have agree : (fun y=>∑ i∈A,χ i y)=ᶠ[𝓝 x](fun y=>∑ i∈S,χ i y) := by
      simpa only [mul_one] using active (fun _ _=>(1:ℝ))
    exact agree.trans mass
  have pA : (∑ i∈A,|fderiv ℝ (χ i) x v|)≤K :=
    (Finset.sum_le_sum_of_subset_of_nonneg (fun i I=>(ac i I).1) (fun i _ _=>abs_nonneg _)).trans pBound
  have M := actualS1_same_finite_smooth_atlas_preserves_uniform_conormal_margin
    A χ u x v t h c δ K (fun i I=>pD i (ac i I).1 (ac i I).2)
    (fun i I=>uD i (ac i I).1 (ac i I).2) mA (fun i I=>pos i (ac i I).1)
    (fun i I=>margin i (ac i I).1 (ac i I).2) (fun i I=>err i (ac i I).1 (ac i I).2) δ₀ pA
  rwa [(active u).fderiv_eq] at M

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_finitely_many_inactive_chart_weights_are_all_zero_in_one_germ
#print axioms EMClassification.Tod4.actualS1_finite_smoothing_conormal_is_strict_from_only_the_true_subordinate_chart_support_germs
