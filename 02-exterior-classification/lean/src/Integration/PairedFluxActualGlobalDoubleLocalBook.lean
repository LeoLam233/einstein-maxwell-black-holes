import integration_tod3.PairedFluxActualClosedDoublePartitionStokes
import integration_tod3.PairedFluxActualPiecewiseCurrentPartition
import integration_tod3.SpinActualCompactCollarPartition
import integration_tod3.SpinActualSamePhysicalCutoffBook

/-! A real compact test on the double is localized in finitely many
genuine collars. The switched scalar current may only be piecewise
smooth, and its intrinsic divergence may have two different traces. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinCompactness SpinWeak RestHarmonic
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def ActualPiecewiseSwitchPhysicalLocalBook
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
    (d : M→ℝ) (j : M→SpaceModel) : Prop :=
  ∀ x,∃ O : Set M,IsOpen O ∧ x∈O ∧
    ∀ χ : M→ℝ,restActualSpatialWrittenSmooth A χ→HasCompactSupport χ→tsupport χ⊆O→
      ∃ C : ActualClosedPhysicalSwitchTile A (actualPiecewiseSwitchedWeightedAt (A:=A) d j χ),
        tsupport χ⊆C.U ∧ IntegrableOn (actualPiecewiseSwitchedWeightedAt (A:=A) d j χ) C.U A.volume

theorem actual_piecewise_physical_cutoff_global_from_tile
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
    (d : M→ℝ) (j : M→SpaceModel) (χ : M→ℝ)
    (C : ActualClosedPhysicalSwitchTile A (actualPiecewiseSwitchedWeightedAt (A:=A) d j χ))
    (supp : tsupport χ⊆C.U)
    (int : IntegrableOn (actualPiecewiseSwitchedWeightedAt (A:=A) d j χ) C.U A.volume) :
    Integrable (actualPiecewiseSwitchedWeightedAt (A:=A) d j χ) A.volume ∧
      (∫ x,actualPiecewiseSwitchedWeightedAt (A:=A) d j χ x ∂A.volume)=0 := by
  let v := actualPiecewiseSwitchedWeightedAt (A:=A) d j χ
  have e : C.U.indicator v=v := by
    funext x
    by_cases h : x∈C.U
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h,
        show v x=0 from actual_piecewise_physical_cutoff_current_zero_off_support d j χ
          (fun y=>h (supp y))]
  refine ⟨?_,?_⟩
  · change Integrable v A.volume
    rw [←e]
    exact (integrable_indicator_iff C.measurable).2 int
  · calc
      (∫ x,v x ∂A.volume)=(∫ x,C.U.indicator v x ∂A.volume) := by rw [e]
      _=(∫ x in C.U,v x ∂A.volume) := integral_indicator C.measurable
      _=0 := C.physicalSwitchTile_stokes int

theorem actual_global_piecewise_double_physical_compact_switch
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [T2Space M] [SecondCountableTopology M]
    [NormalSpace M] [SigmaCompactSpace M] [LocallyCompactSpace M]
    [ChartedSpace SpaceModel M] [IsManifold CutModel ∞ M]
    (d : M→ℝ) (j : M→SpaceModel) (book : ActualPiecewiseSwitchPhysicalLocalBook (A:=A) d j)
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
    obtain ⟨tile,T,J⟩ := Otest k.val (v k) (vs k hk) (C k hk).2.1.mul_right
      (tsupport_mul_subset_left.trans (C k hk).2.2.1)
    exact actual_piecewise_physical_cutoff_global_from_tile d j (v k) tile T J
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

#print axioms actual_piecewise_physical_cutoff_global_from_tile
#print axioms actual_global_piecewise_double_physical_compact_switch
end
end EMClassification.Tod3.SwitchedFlux
