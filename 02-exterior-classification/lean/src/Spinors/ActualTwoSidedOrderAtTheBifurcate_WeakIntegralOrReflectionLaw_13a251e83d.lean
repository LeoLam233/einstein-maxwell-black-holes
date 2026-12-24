import integration_tod3.SpinActualOnTheRealDoubledC30RManifoldTheOneSidedCompactAngularCollarPaysBothOrdersOfTheGlobalWeakMaxwellStokesIdentity
import integration_tod3.SpinActualThePhysicalCollarNeedsOnlyABoundOnTheOriginalBulkSlotsNotABorelExtensionOrAnyAssumedConvergenceIntegralAtTheReflectedSeam
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinRegularization SpinWeak RestHarmonic SwitchedFlux PairedGeometry EMClassification.PairedFlux
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {M Ω:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] [T2Space M] [LocallyCompactSpace M]
  [TopologicalSpace Ω] [CompactSpace Ω] [ChartedSpace SpaceModel M] [IsManifold CutModel ∞ M] [NormalSpace M] [SigmaCompactSpace M]

theorem actual_spin_the_two_genuine_original_order_weak_laws_on_the_bifurcate_double_follow_from_true_interior_components_and_bounded_inward_collar_jets
    (compatible:∀q:M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ q→ restActualSpatialWrittenSmooth A q)
    (U:Set M) (s:M→ℝ) (sc:Continuous s) (ss:restActualSpatialWrittenSmooth A s) (side:U={x|0<s x})
    (ρ:M→M) (v t:M→ℝ) (E Z:M→SpaceModel) (ι:Ω×ℝ→M)
    (cover:∀x∈U,s x≤2→∃y:Ω,ι (y,s x)=x)
    (fixed:∀y,ρ (ι (y,0))=ι (y,0))
    (clock:∀y,t (ι (y,0))=0)
    (tangent:∀y,actualDoubleSwitchedPairing (A:=A) Z s (ι (y,0))=0)
    (openRows:ContinuousOn v U ∧ ContinuousOn (v ∘ ρ) U ∧ ContinuousOn t U ∧ ContinuousOn (actualDoubleSwitchedPairing (A:=A) E s) U ∧ ContinuousOn (actualDoubleSwitchedPairing (A:=A) Z s) U)
    (du dt dz:Ω×ℝ→ℝ) (d:Bool→M→ℝ) (away:∀k x,x∉U→d k x=0):
    let g:=fun y=>(v (ι y))^2
    let f:=fun y=>(v (ρ (ι y)))^2
    let h:=t ∘ ι
    let e:=actualDoubleSwitchedPairing (A:=A) E s ∘ ι
    let z:=actualDoubleSwitchedPairing (A:=A) Z s ∘ ι
    let K:=(univ:Set Ω)×ˢ(Icc (0:ℝ) 2)
    let j:=fun k=>actualSpinPhysicalOriginalHalfSwitchedCurrent U ρ k v t E Z
    (∀a∈({g,f,h,e,z,du,dt,dz}:Set (Ω×ℝ→ℝ)),ContinuousOn a K)→
    (∀y l,l∈Ioo (0:ℝ) 2→HasDerivAt (fun a=>g (y,a)-f (y,a)) (du (y,l)) l ∧ HasDerivAt (fun a=>h (y,a)) (dt (y,l)) l ∧ HasDerivAt (fun a=>z (y,a)) (dz (y,l)) l)→
    (∀k p,p∈U→Nonempty (ActualOriginalInteriorSwitchWindow A (d k) (j k) p))→
    (∀k c,restActualSpatialWrittenSmooth A c→HasCompactSupport c→∃L:ℝ,0≤L ∧ ∀x∈tsupport c,x∈U→s x≤2→|actualPiecewiseSwitchedWeightedAt (A:=A) (d k) (j k) c x|≤L)→
    ∀k:Bool,ActualPhysicalCompactSwitchStokes (A:=A) (d k) (j k):=by
  intro g f h e z K j reg jets localRows bounded
  have interior (k:Bool) (c:M→ℝ) (cs:restActualSpatialWrittenSmooth A c) (ck:HasCompactSupport c) (cu:tsupport c⊆U):Integrable (actualPiecewiseSwitchedWeightedAt (A:=A) (d k) (j k) c) A.volume ∧
      (∫x,actualPiecewiseSwitchedWeightedAt (A:=A) (d k) (j k) c x ∂A.volume)=0:=
    actual_original_interior_native_Maxwell_rows_alone_give_all_compact_weak_switched_tests_with_no_local_Stokes_input U (d k) (j k) (localRows k) compatible c cs ck cu
  refine actual_spin_one_compact_family_of_genuine_facial_Maxwell_and_spinor_jets_closes_the_two_global_original_half_weak_Stokes_laws_without_reflecting_either_field U s sc ss side ρ v t E Z ι cover fixed clock tangent openRows du dt dz d away reg jets ?_ (fun k c cs ck cu=>(interior k c cs ck cu).2)
  intro k c cs ck
  obtain ⟨L,ln,bd⟩:=bounded k c cs ck
  apply actual_spin_the_original_interior_tested_rows_and_a_bound_on_the_compact_face_already_give_the_global_bulk_integrability U s sc ss side (d k) (j k) (fun x off=>⟨away k x off,by simp [j,actualSpinPhysicalOriginalHalfSwitchedCurrent,off]⟩) c cs ck L ln bd
  exact fun q qs qk qu=>(interior k q qs qk qu).1
#print axioms actual_spin_the_two_genuine_original_order_weak_laws_on_the_bifurcate_double_follow_from_true_interior_components_and_bounded_inward_collar_jets
end
end EMClassification.Tod3.SpinEnd
