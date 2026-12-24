import TOD4_GRAPH_APPENDIX_ACTUAL_CANCEL_TRUE_SCALAR_BY_DIVERGENCE_R2

/-! The same signed weak-row integrand is integrable for every
genuine compact test when all coefficients are only continuous
in the physical open chart. No extension of F or G is imposed. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_signedWeakIntegrand_local_continuous_integrable
    (Ω : Opens SpaceModel) (F : SpaceModel→Ix3→ℝ) (G : SpaceModel→ℝ)
    (fc : ∀ i,ContinuousOn (fun x=>F x i) Ω) (gc : ContinuousOn G Ω)
    (φ : SpaceModel→ℝ) (hφ : SmoothLocalTest Ω φ) :
    Integrable (stationaryGraphWeakIntegrand F G φ) volume := by
  let Q := stationaryGraphWeakIntegrand F G φ
  have Z (x : SpaceModel) (h : x∉tsupport φ) : Q x=0 := by
    unfold Q stationaryGraphWeakIntegrand
    simp [fderiv_of_notMem_tsupport ℝ h,image_eq_zero_of_notMem_tsupport h]
  have K : HasCompactSupport Q :=
    hφ.2.1.of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx=>by by_contra h; exact hx (Z x h)) isClosed_closure)
  apply Continuous.integrable_of_hasCompactSupport _ K
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases u : x∈Ω
  · have p (i : Ix3) : ContinuousAt (fun y=>F y i*(fderiv ℝ φ y) (endUnitAxis i)) x :=
      ((fc i).continuousAt (Ω.isOpen.mem_nhds u)).mul
        ((hφ.1.continuous_fderiv (by simp)).continuousAt.clm_apply continuousAt_const)
    have q : ContinuousAt (fun y=>G y*φ y) x :=
      (gc.continuousAt (Ω.isOpen.mem_nhds u)).mul hφ.1.continuous.continuousAt
    have e : Q=(fun y=>
        ((F y 0*(fderiv ℝ φ y) (endUnitAxis 0)+
        F y 1*(fderiv ℝ φ y) (endUnitAxis 1))+
        F y 2*(fderiv ℝ φ y) (endUnitAxis 2))+G y*φ y) := by
      funext y
      unfold Q stationaryGraphWeakIntegrand
      rw [Fin.sum_univ_three]
    rw [e]
    exact (((p 0).add (p 1)).add (p 2)).add q
  · have w : x∉tsupport φ := fun h=>u (hφ.2.2 h)
    have n : ∀ᶠ y in 𝓝 x,y∉tsupport φ := isClosed_closure.isOpen_compl.mem_nhds w
    exact continuousAt_const.congr (n.mono (fun y h=>(Z y h).symm))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_signedWeakIntegrand_local_continuous_integrable
