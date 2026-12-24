import integration_tod3.SpinActualTheContinuousNativeScalarCurvatureIsGloballyBoundedFromOnlyTheTrueFiniteEndPricesAndCompactCore
import integration_tod3.SpinActualOnlyDeepPhysicalCylindersAndTheGenuineCompactCorePayTheSameGlobalWeightAndCutoffVolume

/-! No second geometric end estimates are needed on the copy. Each
labelled deep end is either itself original or is carried to its true
original end by the one reflecting isometry. The signed geometry
chooses the label; height, volume and curvature are preserved. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinWeak RestHarmonic SwitchedFlux SpatialChartCovariance
open scoped Topology ContDiff Manifold BigOperators Matrix ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [T2Space M] [LocallyCompactSpace M] {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_the_original_slabs_and_curvature_pay_all_labelled_copy_ends_under_the_one_genuine_metric_reflection
    (D : ActualSpinEndHeightCover M I) (ρ : M≃ₜ M) (H : ActualNativeSpatialIsometry A ρ)
    (U : Set M) (Uo : IsOpen U)
    (height : ∀ x,D.height (ρ x)=D.height x)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (V : ℝ) (V₀ : 0≤V)
    (vol : ∀ (i : I) (n : ℕ),2≤n→
      A.volume {x : M | x∈U ∧ x∈D.tail i ∧ D.height x∈Icc (n:ℝ) ((n:ℝ)+1)}≤ENNReal.ofReal V)
    (curv : ∀ i,∃ T C : ℝ,∀ x∈U∩D.tail i,T≤D.height x→
      |actualNativeFullScalarCurvature (A.metric x) (A.chart x x)|≤C) :
    let η := fun k : Bool=>if k then ρ else Homeomorph.refl M
    (∀ i,∃ (k : Bool) (j : I) (T : ℝ),∀ x∈D.tail i,T≤D.depth i x→η k x∈U∩D.tail j) →
    (∃ W : ℝ,0≤W ∧ ∀ (i : I) (n : ℕ),
      A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (n:ℝ) ((n:ℝ)+1)}≤ENNReal.ofReal W) ∧
    (∃ Q : ℝ,0≤Q ∧ ∀ x,|actualSpatialAtlasScalarCurvature A x|≤Q) := by
  classical
  intro η marked
  choose k j T leg using marked
  let S := 2+∑ i,|T i|
  have S₂ : 2≤S := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>abs_nonneg (T i)))
  have ST (i : I) : T i≤S := (le_abs_self _).trans
    ((Finset.single_le_sum (fun j _=>abs_nonneg (T j)) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (by norm_num)))
  have ht (b : Bool) (x : M) : D.height (η b x)=D.height x := by
    cases b
    · rfl
    · exact height x
  have MP (b : Bool) : MeasurePreserving (η b) A.volume A.volume := by
    cases b
    · exact MeasurePreserving.id _
    · exact H.actual_reflection_preserves_own_physical_volume
  have bv (i : I) (n : ℕ) (h : S≤(n:ℝ)) :
      A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (n:ℝ) ((n:ℝ)+1)}≤ENNReal.ofReal V := by
    let C := {x : M | x∈U ∧ x∈D.tail (j i) ∧ D.height x∈Icc (n:ℝ) ((n:ℝ)+1)}
    have Cm : MeasurableSet C := Uo.measurableSet.inter
      ((D.tailOpen (j i)).measurableSet.inter (measurableSet_Icc.preimage D.height_smooth.continuous.measurable))
    have n₂ : (2:ℕ)≤n := by exact_mod_cast S₂.trans h
    have incl : {x : M | x∈D.tail i ∧ D.depth i x∈Icc (n:ℝ) ((n:ℝ)+1)}⊆η (k i) ⁻¹' C := by
      rintro x ⟨xi,dx⟩
      have L := leg i x xi ((ST i).trans (h.trans dx.1))
      refine ⟨L.1,L.2,?_⟩
      rw [ht,D.height_on_end i xi,actual_spin_depth_profile_far _ (S₂.trans (h.trans dx.1))]
      exact dx
    calc
      _≤A.volume (η (k i) ⁻¹' C) := measure_mono incl
      _=(Measure.map (η (k i)) A.volume) C := (Measure.map_apply (MP (k i)).measurable Cm).symm
      _=A.volume C := congrArg (fun m : Measure M=>m C) (MP (k i)).map_eq
      _≤ENNReal.ofReal V := vol (j i) n n₂
  refine ⟨D.actual_all_end_slabs_from_only_deep_native_volume_and_the_compact_core (A:=A) S V S₂ V₀ bv,?_⟩
  let R := actualSpatialAtlasScalarCurvature A
  have ri (b : Bool) (x : M) : R (η b x)=R x := by
    cases b
    · rfl
    · exact H.actual_own_scalar_is_reflected_metric_invariant sym pos x
  have Rtail (i : I) : ∃ T C : ℝ,∀ x∈D.tail i,T≤D.depth i x→|R x|≤C := by
    obtain ⟨Q,C,B⟩ := curv (j i)
    refine ⟨max S Q,C,fun x xi hx=>?_⟩
    have sh : S≤D.depth i x := (le_max_left _ _).trans hx
    have L := leg i x xi ((ST i).trans sh)
    have th : D.height (η (k i) x)=D.depth i x := by
      rw [ht,D.height_on_end i xi,actual_spin_depth_profile_far _ (S₂.trans sh)]
    have p := B (η (k i) x) L (th.symm ▸ (le_max_right S Q).trans hx)
    rw [←ri (k i) x]
    exact p
  exact D.actual_continuous_scalar_has_one_global_bound_from_its_real_finite_ends_and_compact_core R
    (actual_spatial_atlas_scalar_production A sm sym pos).1 Rtail

#print axioms ActualSpinEndHeightCover.actual_the_original_slabs_and_curvature_pay_all_labelled_copy_ends_under_the_one_genuine_metric_reflection
end
end EMClassification.Tod3.SpinEnd
