import integration_tod3.SpinActualTheRealCompactSeamUsesFiniteCrossingNativeChartsAndNoTestSpecificFieldExtension
import integration_tod3.SpinActualTwoSidedOrderAtTheBifurcateDoubleNeedsOnlyItsOwnOriginalInteriorNativeMaxwellRowsAndBoundedOneSidedCollarJetsNoWeakIntegralOrReflectionLaw

/-! Both orders of the global weak Stokes law come from the same
physical crossing atlas. Its one-sided chart traces are fixed before
the scalar test is chosen; the true open-half charts serve only the
interior partitions and are not asked to cover the face. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinWeak RestHarmonic SwitchedFlux PairedGeometry
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {M Ω L : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M] [T2Space M] [LocallyCompactSpace M]
  [ChartedSpace SpaceModel M] [IsManifold CutModel ∞ M] [NormalSpace M] [SigmaCompactSpace M]
  [TopologicalSpace Ω] [CompactSpace Ω] [Fintype L] {A : ActualSpatialMetricAtlas M}

theorem actual_spin_one_fixed_real_crossing_atlas_with_only_its_original_traces_pays_both_weak_Stokes_laws_for_all_tests
    (compatible : ∀ q:M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ q → restActualSpatialWrittenSmooth A q)
    (U : Set M) (s : M→ℝ) (sc : Continuous s) (ss : restActualSpatialWrittenSmooth A s) (side : U={x|0<s x})
    (ρ : M→M) (v t : M→ℝ) (E Z : M→SpaceModel) (ι : Ω×ℝ→M)
    (cover : ∀ x∈U,s x≤2→∃ y:Ω,ι (y,s x)=x)
    (fixed : ∀ y,ρ (ι (y,0))=ι (y,0))
    (clock : ∀ y,t (ι (y,0))=0)
    (tangent : ∀ y,actualDoubleSwitchedPairing (A:=A) Z s (ι (y,0))=0)
    (openRows : ContinuousOn v U ∧ ContinuousOn (v ∘ ρ) U ∧ ContinuousOn t U ∧
      ContinuousOn (actualDoubleSwitchedPairing (A:=A) E s) U ∧
      ContinuousOn (actualDoubleSwitchedPairing (A:=A) Z s) U)
    (du dt dz : Ω×ℝ→ℝ) (d : Bool→M→ℝ) (away : ∀ k x,x∉U→d k x=0) (p : L→M) :
    let g := fun y=>(v (ι y))^2
    let f := fun y=>(v (ρ (ι y)))^2
    let h := t ∘ ι
    let e := actualDoubleSwitchedPairing (A:=A) E s ∘ ι
    let z := actualDoubleSwitchedPairing (A:=A) Z s ∘ ι
    let K := (univ : Set Ω) ×ˢ (Icc (0:ℝ) 2)
    let j := fun k=>actualSpinPhysicalOriginalHalfSwitchedCurrent U ρ k v t E Z
    (∀ a∈({g,f,h,e,z,du,dt,dz}:Set (Ω×ℝ→ℝ)),ContinuousOn a K) →
    (∀ y l,l∈Ioo (0:ℝ) 2→HasDerivAt (fun a=>g (y,a)-f (y,a)) (du (y,l)) l ∧
      HasDerivAt (fun a=>h (y,a)) (dt (y,l)) l ∧ HasDerivAt (fun a=>z (y,a)) (dz (y,l)) l) →
    (∀ k p,p∈U→Nonempty (ActualOriginalInteriorSwitchWindow A (d k) (j k) p)) →
    ∀ (B : ∀ k i,ActualOriginalCompactInwardChartTraces A (d k) (j k) (p i)),
      (∀ k x,x∈U→s x≤2→∃ i,x∈(B k i).band) →
      ∀ k,ActualPhysicalCompactSwitchStokes (A:=A) (d k) (j k) := by
  intro g f h e z K j reg jets rows B cov
  refine actual_spin_the_two_genuine_original_order_weak_laws_on_the_bifurcate_double_follow_from_true_interior_components_and_bounded_inward_collar_jets
    compatible U s sc ss side ρ v t E Z ι cover fixed clock tangent openRows du dt dz d away reg jets rows ?_
  intro k c cs _
  exact actual_spin_the_one_finite_real_seam_cover_supplies_uniform_local_bulk_bounds_for_every_actual_compact_test
    U s (d k) (j k) p (B k) (cov k) c cs

#print axioms actual_spin_one_fixed_real_crossing_atlas_with_only_its_original_traces_pays_both_weak_Stokes_laws_for_all_tests
end
end EMClassification.Tod3.SpinEnd
