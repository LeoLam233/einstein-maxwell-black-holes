import integration_tod3.SpinActualPhysicalEndHeight
import integration_tod3.SpinActualReflectedMetricFacts
import integration_tod3.SpinActualMarkedPhysicalEnergyBook
import integration_tod3.SpinActualMarkedFullSourceVanishes

/-! The Dirac source uses a single true scalar curvature on the entire
physical section and, when present, its smooth double. Endwise bounds
and the actual compact core suffice for the global bound; the curvature
on a copy is the same metric scalar, not a new source. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinWeak RestHarmonic SwitchedFlux SpatialChartCovariance
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]

theorem ActualSpinEndHeightCover.actual_continuous_scalar_has_one_global_bound_from_its_real_finite_ends_and_compact_core
    (D : ActualSpinEndHeightCover M I) (R : M→ℝ) (Rc : Continuous R)
    (tail : ∀ i,∃ T C : ℝ,∀ x∈D.tail i,T≤D.depth i x→|R x|≤C) :
    ∃ K : ℝ,0≤K ∧ ∀ x,|R x|≤K := by
  classical
  choose T C hc using tail
  let t := fun i=>max (T i) 0
  let c := fun i=>max (C i) 0
  let S := 2+∑ i,t i
  have ts (i : I) : T i≤S := by
    have a : t i≤∑ j,t j := Finset.single_le_sum (fun j _=>le_max_right (T j) 0) (Finset.mem_univ i)
    exact (le_max_left (T i) 0).trans (a.trans (le_add_of_nonneg_left (by norm_num)))
  have S₂ : 2≤S := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>le_max_right (T i) 0))
  let N := ⋃ i,{x : M | x∈D.tail i ∧ S<D.depth i x}
  let K := Nᶜ
  have Kc : IsCompact K := D.core S S₂
  obtain ⟨L,hL⟩ := (Kc.image Rc.abs).bddAbove
  let G := max L 0+∑ i,c i
  have sn : 0≤∑ i,c i := Finset.sum_nonneg (fun i _=>le_max_right (C i) 0)
  refine ⟨G,add_nonneg (le_max_right _ _) sn,?_⟩
  intro x
  by_cases hx : x∈N
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    have le : c i≤∑ j,c j := Finset.single_le_sum (fun j _=>le_max_right (C j) 0) (Finset.mem_univ i)
    exact (hc i x hi.1 ((ts i).trans hi.2.le)).trans
      ((le_max_left _ _).trans (le.trans (le_add_of_nonneg_left (le_max_right L 0))))
  · exact (hL ⟨x,show x∈K from hx,rfl⟩).trans ((le_max_left _ _).trans (le_add_of_nonneg_right sn))

theorem ActualSpinEndHeightCover.actual_physical_scalar_curvature_and_its_uniform_bound_are_produced_by_the_same_atlas
    (D : ActualSpinEndHeightCover M I) (A : ActualSpatialMetricAtlas M)
    (smooth : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (tail : ∀ i,∃ T C : ℝ,∀ x∈D.tail i,T≤D.depth i x→
      |actualNativeFullScalarCurvature (A.metric x) (A.chart x x)|≤C) :
    let R := actualSpatialAtlasScalarCurvature A
    Continuous R ∧
      (∀ p x,x∈(A.chart p).source→R x=actualNativeFullScalarCurvature (A.metric p) (A.chart p x)) ∧
      (∃ K : ℝ,0≤K ∧ ∀ x,|R x|≤K) ∧
      ∀ ρ : M≃ₜ M,ActualNativeSpatialIsometry A ρ→∀ x,R (ρ x)=R x := by
  intro R
  obtain ⟨Rc,Rp⟩ := actual_spatial_atlas_scalar_production A smooth sym pos
  exact ⟨Rc,Rp,D.actual_continuous_scalar_has_one_global_bound_from_its_real_finite_ends_and_compact_core R Rc tail,
    fun _ H x=>H.actual_own_scalar_is_reflected_metric_invariant sym pos x⟩

theorem actual_compact_annihilator_source_and_regularized_spin_source_are_definitionally_the_same_for_the_exact_cutoff
    {A : ActualSpatialMetricAtlas M} (F : ActualC30RMarkedSpinLift A) (χ τ R : M→ℝ)
    (ξ : ∀ x,F.PhysicalFiber x) :
    ActualC30RFullCutoff.source F χ τ R ξ=
      F.markedSameSpinBookSource τ R (F.actualSquaredCutoffTest χ ξ) :=
  rfl

#print axioms ActualSpinEndHeightCover.actual_continuous_scalar_has_one_global_bound_from_its_real_finite_ends_and_compact_core
#print axioms ActualSpinEndHeightCover.actual_physical_scalar_curvature_and_its_uniform_bound_are_produced_by_the_same_atlas
#print axioms actual_compact_annihilator_source_and_regularized_spin_source_are_definitionally_the_same_for_the_exact_cutoff
end
end EMClassification.Tod3.SpinEnd
