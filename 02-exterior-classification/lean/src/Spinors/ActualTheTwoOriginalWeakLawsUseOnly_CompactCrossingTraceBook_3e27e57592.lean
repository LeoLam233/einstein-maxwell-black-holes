import integration_tod3.SpinActualLocalGenuineInwardNormalSlopesPayBothLinearFluxesWithoutGluingAnyCompetingBoundaryJets
import integration_tod3.SpinActualOneCompactCrossingAtlasPaysBothWeakLawsOfTheSameTrueOriginalHalf

/-! Replace the globally registered normal derivative functions in
the strong formulation by fixed local physical crossing receipts.
Each order uses the same genuine original field and finite crossing
trace book. No proof of derivative agreement on the seam is needed. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinWeak RestHarmonic SwitchedFlux PairedGeometry
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {M Ω I : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M] [T2Space M] [LocallyCompactSpace M]
  [ChartedSpace SpaceModel M] [IsManifold CutModel ∞ M] [NormalSpace M] [SigmaCompactSpace M]
  [TopologicalSpace Ω] [CompactSpace Ω] [Fintype I] {A : ActualSpatialMetricAtlas M}

theorem actual_spin_both_original_weak_Stokes_laws_follow_from_the_fixed_native_crossing_books_and_local_original_normal_slope_prices
    (compatible : ∀ q:M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ q → restActualSpatialWrittenSmooth A q)
    (U : Set M) (s : M→ℝ) (sc : Continuous s) (ss : restActualSpatialWrittenSmooth A s) (side : U={x|0<s x})
    (ρ : M→M) (v t : M→ℝ) (E Z : M→SpaceModel) (ι : Ω×ℝ→M)
    (cover : ∀ x∈U,s x≤2→∃ y:Ω,ι (y,s x)=x)
    (fixed : ∀ y,ρ (ι (y,0))=ι (y,0)) (clock : ∀ y,t (ι (y,0))=0)
    (tangent : ∀ y,actualDoubleSwitchedPairing (A:=A) Z s (ι (y,0))=0)
    (openRows : ContinuousOn v U ∧ ContinuousOn (v ∘ ρ) U ∧ ContinuousOn t U ∧
      ContinuousOn (actualDoubleSwitchedPairing (A:=A) E s) U ∧ ContinuousOn (actualDoubleSwitchedPairing (A:=A) Z s) U)
    (d : Bool→M→ℝ) (off : ∀ k x,x∉U→d k x=0) (p : I→M) :
    let g := fun y=>(v (ι y))^2
    let f := fun y=>(v (ρ (ι y)))^2
    let h := t ∘ ι
    let e := actualDoubleSwitchedPairing (A:=A) E s ∘ ι
    let z := actualDoubleSwitchedPairing (A:=A) Z s ∘ ι
    let j := fun k=>actualSpinPhysicalOriginalHalfSwitchedCurrent U ρ k v t E Z
    (∀ q∈({g,f,h,e,z}:Set (Ω×ℝ→ℝ)),ContinuousOn q ((univ:Set Ω)×ˢIcc (0:ℝ) 2)) →
    ActualInwardLocalNormalSlopeBound 2 (fun y=>g y-f y) →
    ActualInwardLocalNormalSlopeBound 2 h → ActualInwardLocalNormalSlopeBound 2 z →
    (∀ k x,x∈U→Nonempty (ActualOriginalInteriorSwitchWindow A (d k) (j k) x)) →
    ∀ (T : ∀ k i,ActualOriginalCompactInwardChartTraces A (d k) (j k) (p i)),
      (∀ k x,x∈U→s x≤2→∃ i,x∈(T k i).band) →
      ∀ k,ActualPhysicalCompactSwitchStokes (A:=A) (d k) (j k) := by
  intro g f h e z j reg diff time shift localBook T band
  have trace (a : Ω) : g (a,0)=f (a,0) ∧ h (a,0)=0 ∧ z (a,0)=0 :=
    ⟨by dsimp only [g,f];rw [fixed],clock a,tangent a⟩
  obtain ⟨C,C₀,linear⟩ := actual_spin_the_two_genuine_original_switched_normal_currents_are_linear_from_local_inward_slope_bounds_and_only_continuous_face_values
    2 g f h e z reg (fun _ _=>⟨sq_nonneg _,sq_nonneg _⟩) trace diff time shift
  intro k
  have interior (c : M→ℝ) (cs : restActualSpatialWrittenSmooth A c) (ck : HasCompactSupport c) (cu : tsupport c⊆U) :
      Integrable (actualPiecewiseSwitchedWeightedAt (A:=A) (d k) (j k) c) A.volume ∧
      (∫ x,actualPiecewiseSwitchedWeightedAt (A:=A) (d k) (j k) c x ∂A.volume)=0 :=
    actual_original_interior_native_Maxwell_rows_alone_give_all_compact_weak_switched_tests_with_no_local_Stokes_input
      U (d k) (j k) (localBook k) compatible c cs ck cu
  have zero (x : M) (xu : x∉U) : d k x=0 ∧ j k x=0 :=
    ⟨off k x xu,by simp [j,actualSpinPhysicalOriginalHalfSwitchedCurrent,xu]⟩
  have bulk (c : M→ℝ) (cs : restActualSpatialWrittenSmooth A c) (ck : HasCompactSupport c) :
      Integrable (actualPiecewiseSwitchedWeightedAt (A:=A) (d k) (j k) c) A.volume := by
    obtain ⟨L,L₀,bd⟩ := actual_spin_the_one_finite_real_seam_cover_supplies_uniform_local_bulk_bounds_for_every_actual_compact_test
      U s (d k) (j k) p (T k) (band k) c cs
    exact actual_spin_the_original_interior_tested_rows_and_a_bound_on_the_compact_face_already_give_the_global_bulk_integrability
      U s sc ss side (d k) (j k) zero c cs ck L L₀ bd (fun q qs qk qu=>(interior q qs qk qu).1)
  have read (x : M) (ux : x∈U) : actualDoubleSwitchedPairing (A:=A) (j k) s x=
      pairedNormalFlux ((if k then v (ρ x) else v x)^2) ((if k then v x else v (ρ x))^2)
        (t x) (actualDoubleSwitchedPairing (A:=A) E s x) (actualDoubleSwitchedPairing (A:=A) Z s x) := by
    rw [actual_spin_the_native_folded_current_tests_the_true_original_maxwell_fields_only_on_their_own_half,Set.indicator_of_mem ux]
  have normal : ContinuousOn (actualDoubleSwitchedPairing (A:=A) (j k) s) U := by
    apply ContinuousOn.congr _ (fun x ux=>read x ux)
    obtain ⟨vc,wc,tc,ec,zc⟩ := openRows
    have cont (a b : M→ℝ) (ac : ContinuousOn a U) (bc : ContinuousOn b U) :
        ContinuousOn (fun x=>pairedNormalFlux (a x^2) (b x^2) (t x)
          (actualDoubleSwitchedPairing (A:=A) E s x) (actualDoubleSwitchedPairing (A:=A) Z s x)) U := by
      have add := (ac.pow 2).add (bc.pow 2)
      have sub := (ac.pow 2).sub (bc.pow 2)
      have eq := fun x hx=>(sub x hx).max ((tc.mul add) x hx)
      exact ((continuousOn_const.mul eq).mul ec).sub (add.mul zc)
    cases k
    · exact cont v (v ∘ ρ) vc wc
    · exact cont (v ∘ ρ) v wc vc
  apply actual_spin_the_physical_normal_linear_face_price_and_original_interior_Stokes_produce_the_global_weak_identity_for_each_compact_test
    s sc ss U side (d k) (j k) zero bulk (fun c cs ck cu=>(interior c cs ck cu).2) normal C C₀
  intro x xu hx
  obtain ⟨a,eq⟩ := cover x xu hx
  have xp : 0<s x := by simpa only [side,Set.mem_ofPred_eq] using xu
  have L := linear (a,s x) ⟨mem_univ _,xp.le,hx⟩
  rw [read x xu]
  cases k
  · simpa [g,f,h,e,z,eq] using L.1
  · simpa [g,f,h,e,z,eq] using L.2

#print axioms actual_spin_both_original_weak_Stokes_laws_follow_from_the_fixed_native_crossing_books_and_local_original_normal_slope_prices
end
end EMClassification.Tod3.SpinEnd
