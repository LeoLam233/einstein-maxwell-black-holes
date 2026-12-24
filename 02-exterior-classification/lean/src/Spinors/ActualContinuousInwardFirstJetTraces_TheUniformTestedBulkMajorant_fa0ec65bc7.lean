import integration_tod3.SpinActualTheUndifferentiatedMaxSwitchHasExplicitTestedBulkBoundsFromBothGenuineOneSidedFirstJetsOnEveryPhysicalCollarWindow

/-! The collar bulk bound is an ordinary compactness consequence of the
genuine one-sided jets. Only their continuous traces are used at the
boundary; the real derivatives are identified strictly on the inward band.
No regularity of the switched maximum or extended Maxwell field is used. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinCompactness
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem actual_spin_finitely_many_continuous_inward_scalar_rows_have_one_compact_bound
    {I X : Type*} [Fintype I] [TopologicalSpace X]
    (K : Set X) (kc : IsCompact K) (a : I→X→ℝ) (ac : ∀ i,ContinuousOn (a i) K) :
    ∃ C : ℝ,0≤C ∧ ∀ i x,x∈K→|a i x|≤C := by
  classical
  have each (i : I) : ∃ C : ℝ,∀ x∈K,|a i x|≤C := by
    obtain ⟨r,hr⟩ := (kc.image_of_continuousOn (ac i).abs).bddAbove
    exact ⟨r,fun x hx=>hr ⟨x,hx,rfl⟩⟩
  choose C hc using each
  let T := fun i=>max (C i) 0
  have tn (i : I) : 0≤T i := le_max_right _ _
  refine ⟨∑ i,T i,Finset.sum_nonneg (fun i _=>tn i),?_⟩
  intro i x hx
  calc
    |a i x|≤C i := hc i x hx
    _≤T i := le_max_left _ _
    _≤∑ k,T k := Finset.single_le_sum (fun k _=>tn k) (Finset.mem_univ i)

theorem actual_spin_the_compact_inward_jet_traces_supply_the_tested_bulk_bound_without_continuity_of_the_switch_divergence
    (K U : Set SpaceModel) (kc : IsCompact K) (uK : U⊆K)
    (h : SpatialCov2) (a b c : SpaceModel→ℝ) (E J : SpaceModel→Tangent)
    (q : Fin 5→SpaceModel→ℝ) (g : (Fin 5×Ix3)→SpaceModel→ℝ)
    (qc : ∀ i,ContinuousOn (q i) K) (gc : ∀ i,ContinuousOn (g i) K)
    (qr : ∀ y∈U,q 0 y=a y ∧ q 1 y=b y ∧ q 2 y=c y ∧
      q 3 y=actualHorizontalIntrinsicDivergence h E y ∧ q 4 y=actualHorizontalIntrinsicDivergence h J y)
    (gr : ∀ y∈U,∀ i : Ix3,g (0,i) y=normCutSpatialPartial a y i ∧ g (1,i) y=normCutSpatialPartial b y i ∧
      g (2,i) y=normCutSpatialPartial c y i ∧ g (3,i) y=E y i ∧ g (4,i) y=J y i) :
    ∃ L : ℝ,0≤L ∧ ∀ y∈U,|actual_native_switch_cutoff_read h a b c E J y|≤L := by
  obtain ⟨Q,Qn,QB⟩ := actual_spin_finitely_many_continuous_inward_scalar_rows_have_one_compact_bound K kc q qc
  obtain ⟨G,Gn,GB⟩ := actual_spin_finitely_many_continuous_inward_scalar_rows_have_one_compact_bound K kc g gc
  let C := max Q G
  have Cn : 0≤C := Qn.trans (le_max_left _ _)
  refine ⟨7*C^3+4*C^2,add_nonneg (mul_nonneg (by norm_num) (pow_nonneg Cn _))
    (mul_nonneg (by norm_num) (pow_nonneg Cn _)),?_⟩
  intro y yu
  have yk := uK yu
  have qb (i : Fin 5) : |q i y|≤C := (QB i y yk).trans (le_max_left _ _)
  have gb (i : Fin 5×Ix3) : |g i y|≤C := (GB i y yk).trans (le_max_right _ _)
  obtain ⟨a0,b0,c0,e1,j1⟩ := qr y yu
  refine actual_spin_the_real_switched_compact_test_at_a_face_point_has_a_polynomial_bound_in_only_its_ordinary_inward_jets
    h a b c E J y C Cn (a0 ▸ qb 0) (b0 ▸ qb 1) (c0 ▸ qb 2) ?_ ?_ ?_ ?_ ?_ (e1 ▸ qb 3) (j1 ▸ qb 4)
  · intro i
    exact (gr y yu i).1 ▸ gb (0,i)
  · intro i
    exact (gr y yu i).2.1 ▸ gb (1,i)
  · intro i
    exact (gr y yu i).2.2.1 ▸ gb (2,i)
  · intro i
    exact (gr y yu i).2.2.2.1 ▸ gb (3,i)
  · intro i
    exact (gr y yu i).2.2.2.2 ▸ gb (4,i)

theorem actual_spin_a_finite_cover_of_inward_bands_pays_one_real_bulk_bound_for_the_same_physical_test
    {I X : Type*} [Fintype I] (U : Set X) (B : I→Set X) (d : X→ℝ)
    (cover : ∀ x∈U,∃ i,x∈B i)
    (localBound : ∀ i,∃ L : ℝ,0≤L ∧ ∀ x∈B i,|d x|≤L) :
    ∃ L : ℝ,0≤L ∧ ∀ x∈U,|d x|≤L := by
  classical
  choose K Kn Kb using localBound
  refine ⟨∑ i,K i,Finset.sum_nonneg (fun i _=>Kn i),?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := cover x hx
  exact (Kb i x hi).trans (Finset.single_le_sum (fun k _=>Kn k) (Finset.mem_univ i))

#print axioms actual_spin_finitely_many_continuous_inward_scalar_rows_have_one_compact_bound
#print axioms actual_spin_the_compact_inward_jet_traces_supply_the_tested_bulk_bound_without_continuity_of_the_switch_divergence
#print axioms actual_spin_a_finite_cover_of_inward_bands_pays_one_real_bulk_bound_for_the_same_physical_test
end
end EMClassification.Tod3.SwitchedFlux
