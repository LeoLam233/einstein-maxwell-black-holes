import integration_tod3.RestActualSpatialDivergenceOneChart

/-! Genuine compact integration by parts in the common physical
spatial volume. The partition is chosen by an actual finite
subcover, each summand is the same localized vector's divergence,
and the first cutoff derivatives cancel before integration. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford ContinuousLinearMap
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false

theorem RestActualSpatialDivergenceField.partition_pairing_zero
    {M I : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}
    (W : RestActualSpatialDivergenceField A) (w : I→M→ℝ) (N : Finset I)
    (ws : ∀ k∈N,restActualSpatialWrittenSmooth A (w k))
    (x : M) (sum : (fun y=>∑ k∈N,w k y)=ᶠ[𝓝 x](fun _=>(1:ℝ))) :
    (∑ k∈N,W.pairing (w k) x)=0 := by
  let e := A.chart x
  let z := e x
  let b := fun k=>w k ∘ e.symm
  have xs := A.memSource x
  have zT := e.map_source xs
  have D : Tendsto e.symm (𝓝 z) (𝓝 x) := by
    have h := (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds zT)).tendsto
    rw [e.left_inv xs] at h
    exact h
  have E : (fun y=>∑ k∈N,b k y)=ᶠ[𝓝 z](fun _=>(1:ℝ)) := sum.comp_tendsto D
  have bd (k : I) (hk : k∈N) : DifferentiableAt ℝ (b k) z :=
    (((ws k hk x) z zT).contDiffAt (e.open_target.mem_nhds zT)).differentiableAt (by simp)
  have S := (HasFDerivAt.fun_sum (u:=N) (fun k hk=>(bd k hk).hasFDerivAt)).fderiv
  rw [E.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) z).fderiv] at S
  change (∑ k∈N,(fderiv ℝ (b k) z) (W.vector x z))=0
  rw [←sum_apply,←S]
  rfl

theorem RestActualSpatialDivergenceField.compact_actual_divergence_zero
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty M] [T2Space M] [SecondCountableTopology M]
    [NormalSpace M] [SigmaCompactSpace M] [LocallyCompactSpace M]
    [ChartedSpace SpaceModel M] [IsManifold CutModel ∞ M]
    {A : ActualSpatialMetricAtlas M} (W : RestActualSpatialDivergenceField A)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (K : Set M) (Kc : IsCompact K)
    (off : ∀ x∉K,W.divergence x=0 ∧ W.vector x (A.chart x x)=0) :
    (∫ x,W.divergence x ∂A.volume)=0 := by
  let : IsLocallyFiniteMeasure A.volume := A.volume_locallyFinite
  obtain ⟨w,N,C,P⟩ := actual_spatial_collar_compact_neighborhood_partition CutModel Kc
    (fun x=> (A.chart x.val).source) (fun x=>(A.chart x.val).open_source)
    (fun x=>A.memSource x.val)
  have ws (k : K) (hk : k∈N) := compatible (w k) (C k hk).1
  have EI (k : K) (hk : k∈N) : Integrable (W.cutoff (w k) (ws k hk)).divergence A.volume := by
    let B := W.cutoff (w k) (ws k hk)
    have H : tsupport B.divergence⊆tsupport (w k) := by
      apply closure_minimal _ (isClosed_tsupport _)
      intro x hx
      by_contra no
      exact hx (W.cutoff_zero_off_tsupport (w k) (ws k hk) x no)
    exact B.divContinuous.integrable_of_hasCompactSupport ((C k hk).2.1.of_isClosed_subset
      (isClosed_tsupport _) H)
  let V : K→M→ℝ := fun k x=>w k x*W.divergence x+W.pairing (w k) x
  have EK (k : K) (hk : k∈N) : V k=(W.cutoff (w k) (ws k hk)).divergence := rfl
  have summation (x : M) : (∑ k∈N,V k x)=W.divergence x := by
    unfold V
    by_cases hx : x∈K
    · have h := W.partition_pairing_zero w N ws x (P x hx)
      rw [Finset.sum_add_distrib,h,add_zero,←Finset.sum_mul,(P x hx).eq_of_nhds,one_mul]
    · have h := off x hx
      have w0 (k : K) : W.pairing (w k) x=0 := by
        unfold RestActualSpatialDivergenceField.pairing
        rw [h.2,map_zero]
      simp only [h.1,mul_zero,w0,add_zero,Finset.sum_const_zero]
  rw [←funext summation,integral_finsetSum N (fun k hk=>by rw [EK k hk]; exact EI k hk)]
  apply Finset.sum_eq_zero
  intro k hk
  rw [EK k hk]
  exact W.cutoff_one_chart_integral_zero k.val (w k) (ws k hk) (C k hk).2.1 (C k hk).2.2.1

theorem RestActualSpatialDivergenceField.native_global_compact_test
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty M] [T2Space M] [SecondCountableTopology M]
    [NormalSpace M] [SigmaCompactSpace M] [LocallyCompactSpace M]
    [ChartedSpace SpaceModel M] [IsManifold CutModel ∞ M]
    {A : ActualSpatialMetricAtlas M} (W : RestActualSpatialDivergenceField A)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (φ : M→ℝ) (φs : restActualSpatialWrittenSmooth A φ) (φK : HasCompactSupport φ) :
    (∫ x,φ x*W.divergence x+W.pairing φ x ∂A.volume)=0 := by
  let B := W.cutoff φ φs
  change (∫ x,B.divergence x ∂A.volume)=0
  apply B.compact_actual_divergence_zero compatible (tsupport φ) φK
  intro x hx
  refine ⟨W.cutoff_zero_off_tsupport φ φs x hx,?_⟩
  change φ ((A.chart x).symm (A.chart x x)) • W.vector x (A.chart x x)=0
  rw [(A.chart x).left_inv (A.memSource x),image_eq_zero_of_notMem_tsupport hx,zero_smul]

#print axioms RestActualSpatialDivergenceField.partition_pairing_zero
#print axioms RestActualSpatialDivergenceField.compact_actual_divergence_zero
#print axioms RestActualSpatialDivergenceField.native_global_compact_test
end
end EMClassification.Tod3.RestHarmonic
