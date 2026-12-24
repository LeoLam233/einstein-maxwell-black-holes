import integration_tod3.SpinActualEveryTrueInteriorChartOfTheUnreflectedHalfComputesWeakSwitchedStokesFromItsOwnTwoSmoothBranchesAndTheActualPhysicalVolume

namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinCompactness SpinWeak RestHarmonic
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {M:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] [T2Space M]
  [LocallyCompactSpace M] [ChartedSpace SpaceModel M] [IsManifold CutModel ∞ M]
  [NormalSpace M] [SigmaCompactSpace M]

theorem actual_original_interior_native_Maxwell_rows_alone_give_all_compact_weak_switched_tests_with_no_local_Stokes_input
    (U:Set M) (d:M→ℝ) (j:M→SpaceModel)
    (native:∀p∈U,Nonempty (ActualOriginalInteriorSwitchWindow A d j p))
    (compatible:∀φ:M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ→ restActualSpatialWrittenSmooth A φ)
    (c:M→ℝ) (cs:restActualSpatialWrittenSmooth A c) (cK:HasCompactSupport c) (cu:tsupport c⊆U):
    Integrable (actualPiecewiseSwitchedWeightedAt (A:=A) d j c) A.volume ∧ (∫x,actualPiecewiseSwitchedWeightedAt (A:=A) d j c x ∂A.volume)=0:=by
  classical
  let K:=tsupport c
  let W:=fun k:K=>Classical.choice (native k.val (cu k.property))
  obtain ⟨w,N,C,P⟩:=actual_spatial_collar_compact_neighborhood_partition CutModel cK (fun k:K=>(W k).patch) (fun k=>(W k).openPatch) (fun k=>(W k).center)
  let v:K→M→ℝ:=fun i x=>w i x*c x
  have vs (k:K) (hk:k∈N):restActualSpatialWrittenSmooth A (v k):=fun p=>(compatible (w k) (C k hk).1 p).mul (cs p)
  have H (k:K) (hk:k∈N):Integrable (actualPiecewiseSwitchedWeightedAt (A:=A) d j (v k)) A.volume ∧ (∫x,actualPiecewiseSwitchedWeightedAt (A:=A) d j (v k) x ∂A.volume)=0:=
    ((W k).real_original_only_interior_test (v k) (vs k hk) (C k hk).2.1.mul_right (tsupport_mul_subset_left.trans (C k hk).2.2.1)).2
  have S (x : M) :
      (∑ k∈N,actualPiecewiseSwitchedWeightedAt (A:=A) d j (v k) x)=
        actualPiecewiseSwitchedWeightedAt (A:=A) d j c x := by
    by_cases Hx : x∈K
    · apply actual_piecewise_physical_test_partition_same_current N d j v c x
      · intro i hi
        let p := A.chart x
        have z := p.map_source (A.memSource x)
        exact (((vs i hi x) (p x) z).contDiffAt (p.open_target.mem_nhds z)).differentiableAt (by simp)
      · filter_upwards [P x Hx] with y hy
        change (∑ k∈N,w k y*c y)=c y
        rw [←Finset.sum_mul,hy,one_mul]
    · have T (k : K) : actualPiecewiseSwitchedWeightedAt (A:=A) d j (v k) x=0 :=
        actual_piecewise_physical_cutoff_current_zero_off_support d j (v k)
          (fun h=>Hx (tsupport_mul_subset_right h))
      simp only [T,Finset.sum_const_zero,actual_piecewise_physical_cutoff_current_zero_off_support d j c Hx]
  rw [←funext S]
  refine ⟨integrable_finsetSum N (fun k hk=>(H k hk).1),?_⟩
  rw [integral_finsetSum N (fun k hk=>(H k hk).1)]
  exact Finset.sum_eq_zero (fun k hk=>(H k hk).2)
#print axioms actual_original_interior_native_Maxwell_rows_alone_give_all_compact_weak_switched_tests_with_no_local_Stokes_input
end
end EMClassification.Tod3.SwitchedFlux
