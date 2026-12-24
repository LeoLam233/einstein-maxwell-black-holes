import integration_tod3.PairedFluxActualOriginalHalfSwitchStokes

/-! Genuine compact local subtraction can be produced from the
original side alone. A cutoff may extend into the copy, but one
physical collar only contains the intersection of its support with
the original half, and the unused copy never needs a field germ. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinCompactness SpinWeak RestHarmonic
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8900000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def ActualPhysicalCompactSwitchStokes
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
    (d : M→ℝ) (j : M→SpaceModel) : Prop :=
  ∀ c : M→ℝ,restActualSpatialWrittenSmooth A c→HasCompactSupport c→
    Integrable (actualPiecewiseSwitchedWeightedAt (A:=A) d j c) A.volume ∧
    (∫ x,actualPiecewiseSwitchedWeightedAt (A:=A) d j c x ∂A.volume)=0

def ActualOriginalHalfSwitchLocalBook
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
    (W : Set M) (d : M→ℝ) (j : M→SpaceModel) : Prop :=
  ∀ x,∃ O : Set M,IsOpen O ∧ x∈O ∧
    ∀ c : M→ℝ,restActualSpatialWrittenSmooth A c→HasCompactSupport c→tsupport c⊆O→
      (tsupport c∩W⊆(∅ : Set M)) ∨
      ∃ C : ActualNativeSwitchedCollar A,
        tsupport c∩W⊆C.U ∧
        actualPiecewiseSwitchedWeightedAt (A:=A) d j c=ᵐ[A.volume.restrict C.U] C.physicalBorelReader ∧
        C.face C.far=C.face C.near

theorem actual_original_half_local_receipts_produce_global_compact_Stokes
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [T2Space M] [SecondCountableTopology M]
    [NormalSpace M] [SigmaCompactSpace M] [LocallyCompactSpace M]
    [ChartedSpace SpaceModel M] [IsManifold CutModel ∞ M]
    (W : Set M) (d : M→ℝ) (j : M→SpaceModel)
    (zero : ∀ z∉W,d z=0 ∧ j z=0) (book : ActualOriginalHalfSwitchLocalBook (A:=A) W d j)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (c : M→ℝ) (cs : restActualSpatialWrittenSmooth A c) (cK : HasCompactSupport c) :
    Integrable (actualPiecewiseSwitchedWeightedAt (A:=A) d j c) A.volume ∧
      (∫ x,actualPiecewiseSwitchedWeightedAt (A:=A) d j c x ∂A.volume)=0 := by
  classical
  choose O Oopen Ocent Otest using book
  let K := tsupport c
  obtain ⟨w,N,C,P⟩ := actual_spatial_collar_compact_neighborhood_partition CutModel cK
    (fun k : K=>O k.val) (fun k=>Oopen k.val) (fun k=>Ocent k.val)
  let v : K→M→ℝ := fun k x=>w k x*c x
  have vs (k : K) (hk : k∈N) : restActualSpatialWrittenSmooth A (v k) :=
    fun p=>(compatible (w k) (C k hk).1 p).mul (cs p)
  have H (k : K) (hk : k∈N) :
      Integrable (actualPiecewiseSwitchedWeightedAt (A:=A) d j (v k)) A.volume ∧
      (∫ x,actualPiecewiseSwitchedWeightedAt (A:=A) d j (v k) x ∂A.volume)=0 := by
    rcases Otest k.val (v k) (vs k hk) (C k hk).2.1.mul_right
      (tsupport_mul_subset_left.trans (C k hk).2.2.1) with off|⟨tile,T,J,ends⟩
    · have E : actualPiecewiseSwitchedWeightedAt (A:=A) d j (v k)=(fun _=>0) := by
        funext x
        exact actual_piecewise_zero_copy_test_is_zero_off_own_half_and_support W d j (v k) x zero
          (fun h=>notMem_empty _ (off h))
      rw [E,integral_zero]
      exact ⟨integrable_zero M ℝ A.volume,rfl⟩
    · exact actual_one_original_half_collar_test_integral_zero_on_full_double W d j (v k) zero tile T J ends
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

#print axioms actual_original_half_local_receipts_produce_global_compact_Stokes
end
end EMClassification.Tod3.SwitchedFlux