import TOD4_GRAPH_APPENDIX_ACTUAL_UNIFORM_L2_MULTIPLIER_R2

/-! The varying coefficient is evaluated on the same compact
real chart. Uniform convergence of the actual jets supplies
the scalar multiplier's exact uniform error, rather than an
extra sequence of error bounds. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

theorem actualGraph_uniformOn_error_of_bounded_scalar_fields
    {X : Type*} (a : ℕ→X→ℝ) (A : X→ℝ) (S : Set X)
    (C : ℝ) (hC : 0≤C) (U : TendstoUniformlyOn a A atTop S)
    (ab : ∀ n x,x∈S→|a n x|≤C) (Ab : ∀ x∈S,|A x|≤C) :
    ∃ δ : ℕ→ℝ,(∀ n,0≤δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ n x,x∈S→|a n x-A x|≤δ n := by
  let Q := fun n=>insert (0:ℝ) ((fun x=>|a n x-A x|) '' S)
  let d := fun n=>sSup (Q n)
  have qN (n : ℕ) : (Q n).Nonempty := ⟨0,mem_insert _ _⟩
  have qB (n : ℕ) : BddAbove (Q n) := by
    refine ⟨C+C,?_⟩
    rintro y (rfl|⟨x,hx,rfl⟩)
    · exact add_nonneg hC hC
    · exact (abs_sub _ _).trans (add_le_add (ab n x hx) (Ab x hx))
  have d₀ (n : ℕ) : 0≤d n := le_csSup (qB n) (mem_insert _ _)
  have T : Tendsto d atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    rw [Metric.tendstoUniformlyOn_iff] at U
    filter_upwards [U (ε/2) (half_pos hε)] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (d₀ n)]
    apply lt_of_le_of_lt (csSup_le (qN n) ?_) (half_lt_self hε)
    rintro x (rfl|⟨y,hy,rfl⟩)
    · exact (half_pos hε).le
    · have h := (hn y hy).le
      simpa only [Real.dist_eq,abs_sub_comm] using h
  exact ⟨d,d₀,T,fun n x hx=>le_csSup (qB n) (mem_insert_of_mem _ ⟨x,hx,rfl⟩)⟩

theorem actualGraph_uniformOn_multiplier_same_L2
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (S : Set X) (hS : MeasurableSet S)
    (a f : ℕ→X→ℝ) (A u : X→ℝ)
    (ma : ∀ n,AEStronglyMeasurable (a n) (μ.restrict S))
    (mA : AEStronglyMeasurable A (μ.restrict S))
    (fI : ∀ n,MemLp (f n) 2 (μ.restrict S)) (uI : MemLp u 2 (μ.restrict S))
    (C : ℝ) (hC : 0≤C) (U : TendstoUniformlyOn a A atTop S)
    (ab : ∀ n x,x∈S→|a n x|≤C) (Ab : ∀ x∈S,|A x|≤C)
    (fL : Tendsto (fun n=>∫ x in S,(f n x-u x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x in S,(a n x*f n x-A x*u x)^2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,D,H⟩ := actualGraph_uniformOn_error_of_bounded_scalar_fields a A S C hC U ab Ab
  exact actualGraph_uniform_multiplier_strong_L2 a f A u ma mA fI uI C hC δ hδ D
    (fun n=>(ae_restrict_mem hS).mono (ab n)) (fun n=>(ae_restrict_mem hS).mono (H n)) fL

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_uniformOn_error_of_bounded_scalar_fields
#print axioms EMClassification.Tod4.actualGraph_uniformOn_multiplier_same_L2
