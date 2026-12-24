import TOD6_HORIZON_CENTERED_PHYSICAL_CUBE_BALLS_R2

/-! The two phases are measured on the same cube; no independent
positive-volume assumption is made for a difference quotient. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology
noncomputable section

theorem actualGraph_one_real_phase_half
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (w : X→ℝ) (m : ℝ) :
    (1/2)*(μ univ).toReal≤(μ {x|m≤w x}).toReal ∨
      (1/2)*(μ univ).toReal≤(μ {x|w x≤m}).toReal := by
  let P : Set X := {x|m≤w x}
  let N : Set X := {x|w x≤m}
  have U : P∪N=univ := by
    ext x
    change (m≤w x ∨ w x≤m) ↔ True
    exact iff_true_intro (le_total m (w x))
  have h := measure_union_le P N (μ:=μ)
  rw [U] at h
  have t := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ P,measure_ne_top μ N⟩) h
  rw [ENNReal.toReal_add (measure_ne_top μ P) (measure_ne_top μ N)] at t
  by_contra! hn
  linarith only [hn.1,hn.2,t]

theorem actualGraph_oscillation_from_two_signed_positive_phases
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (w : X→ℝ) (Q : Set X) {l S η a : ℝ}
    (hη : 0≤η) (hη₁ : η≤1) (ha : 0≤a) (hl : l≤S)
    (hW : ∀ x∈Q,w x∈Icc l S)
    (plus : (1/2)*(μ univ).toReal≤(μ {x|(l+S)/2≤w x}).toReal →
      ∀ x∈Q,η*((S-l)/2+a)≤w x-l+a)
    (minus : (1/2)*(μ univ).toReal≤(μ {x|w x≤(l+S)/2}).toReal →
      ∀ x∈Q,η*((S-l)/2+a)≤S-w x+a) :
    ∃ L U : ℝ,l≤L ∧ U≤S ∧ L≤U ∧
      U-L≤(1-η/2)*(S-l)+a ∧ ∀ x∈Q,w x∈Icc L U := by
  have hGap : 0≤S-l := sub_nonneg.mpr hl
  have hδ : η*(S-l)/2-a≤S-l := by
    have q := mul_le_mul_of_nonneg_right hη₁ hGap
    nlinarith only [hGap,ha,q]
  rcases actualGraph_one_real_phase_half μ w ((l+S)/2) with hP|hN
  · let L := max l (l+η*(S-l)/2-a)
    have hLU : L≤S := max_le hl (by linarith only [hδ])
    refine ⟨L,S,le_max_left _ _,le_rfl,hLU,?_,?_⟩
    · have hL : l+η*(S-l)/2-a≤L := le_max_right _ _
      nlinarith only [hL]
    · intro x hx
      have H := plus hP x hx
      have g := mul_nonneg hη ha
      exact ⟨max_le (hW x hx).1 (by nlinarith only [H,g]),(hW x hx).2⟩
  · let U := min S (S-η*(S-l)/2+a)
    have hLU : l≤U := le_min hl (by linarith only [hδ])
    refine ⟨l,U,le_rfl,min_le_left _ _,hLU,?_,?_⟩
    · have hU : U≤S-η*(S-l)/2+a := min_le_right _ _
      nlinarith only [hU]
    · intro x hx
      have H := minus hN x hx
      have g := mul_nonneg hη ha
      exact ⟨(hW x hx).1,le_min (hW x hx).2 (by nlinarith only [H,g])⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_one_real_phase_half
#print axioms EMClassification.Tod4.actualGraph_oscillation_from_two_signed_positive_phases