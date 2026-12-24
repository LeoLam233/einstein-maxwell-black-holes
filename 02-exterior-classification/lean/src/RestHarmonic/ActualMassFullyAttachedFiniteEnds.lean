import integration_tod3.RestActualInnerUnifiedGeometry
import integration_tod3.RestActualOuterSameADMDeepWindow
import integration_tod3.RestActualMassSameGraphCaccioppoliClosure

/-! The C30R positive-mass identity from one original maximal graph and
its real finite ends. The actual ADM sphere selects the outer flux;
compact face and cylinder geometry supply their own vanishing pairings.
No independent flux, cutoff, proof of integrability, or a priori
compact superlevel is an input to this joined proof. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function MeasureTheory Tod4 SpinClifford Recovery RestNewton
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

theorem rest_mass_actual_positive_same_ADM_from_original_graph_and_real_ends
    {Y I : Type*} [Fintype I] [Nonempty I]
    [TopologicalSpace Y] [PreconnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty Y] [T2Space Y] [SecondCountableTopology Y] [NormalSpace Y]
    [SigmaCompactSpace Y] [LocallyCompactSpace Y] [ChartedSpace SpaceModel Y]
    [IsManifold CutModel ∞ Y]
    (A : ActualSpatialMetricAtlas Y) (N Q : Y→ℝ)
    (Cgraph : ∀ y,RestMassActualAtlasFoliationChart A N Q y)
    (compat : ∀ φ : Y→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ→ restActualSpatialWrittenSmooth A φ)
    (p : Y)
    (smooth : ∀ q x,x∈(A.chart q).source∩(A.chart p).source→
      ContDiffAt ℝ ∞ (A.transition q p) (A.chart q x))
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S0 : ℝ}
    (L : RestActualCriticalPhysicalData C τ S0)
    (tail : ∀ x : SpaceModel,S0<‖x‖→ restTimeWrittenSlice τ x∈V)
    (m : ℝ) (adm : Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut C τ)) atTop (𝓝 m))
    (W : RestMassOriginalPhysicalGraphFar C τ)
    (sameH : ∀ y∈restActualExteriorOpen W.R,A.metric p y=W.h y)
    (sameN : ∀ y∈restActualExteriorOpen W.R,N ((A.chart p).symm y)=W.N y)
    (onEnd : restActualExteriorOpen W.R⊆(A.chart p).target)
    (closedTail : ∀ r>W.R,IsClosed {x : Y | x∈(A.chart p).source ∧ r≤‖A.chart p x‖})
    (n₀ : GraphUnitSphere)
    (P : I→RestMassActualEscapingCollar A)
    (geometric : ∀ i,RestMassActualInnerPhysicalGeometry (P i) N)
    (sepInner : Pairwise (fun i j=>Disjoint (P i).U (P j).U))
    (sepOuter : ∀ i,Disjoint {x : Y | x∈(A.chart p).source ∧ W.R<‖A.chart p x‖} (P i).U)
    (deep : ∀ i,∀ a : ℝ,∃ y∈(P i).U,a≤(P i).σ y)
    (core : ∀ r>W.R,∀ b : I→ℝ,(∀ i,(P i).base≤b i)→
      IsCompact {x : Y | ¬(x∈(A.chart p).source ∧ r≤‖A.chart p x‖) ∧
        ∀ i,¬ (x∈(P i).U ∧ b i≤(P i).σ x)}) :
    Integrable (restMassActualAtlasLapseEnergy A N Q) A.volume ∧
      (∫ x,restMassActualAtlasLapseEnergy A N Q x ∂A.volume)=4*Real.pi*m ∧
      0<m ∧ ∀ x,0<N x ∧ N x<1 := by
  classical
  let dim : Module.finrank ℝ SpaceTimeModel=4 := finrank_euclideanSpace_fin
  let J := rest_mass_actual_lapse_atlas_native_Jacobi_from_original_foliation_charts A N Q Cgraph dim
  let D := restMassActualOriginalLapseJacobiDivergence A N Q Cgraph dim
  have Nc : Continuous N := rest_actual_native_written_smooth_is_continuous N J.1
  have hA := rest_mass_actual_original_atlas_metric_positive_produced A N Q Cgraph
  have ends (i : I) := rest_mass_actual_physical_inner_geometry_supplies_lapse_and_cutoffs
    (P i) N Nc hA (geometric i)
  have N0 (y : SpaceModel) (hy : y∈restActualExteriorOpen W.R) : 0≤W.N y :=
    sameN y hy ▸ (J.2.1 ((A.chart p).symm y)).le
  have outTrace : ∀ ε>0,∃ r>W.R,∀ x∈(A.chart p).source,r≤‖A.chart p x‖→|N x-1|≤ε := by
    intro ε ε0
    obtain ⟨r,hR,R⟩ := rest_mass_actual_original_lapse_uniform_on_same_harmonic_cut L tail m adm W N0 n₀ ε ε0
    refine ⟨r,hR,fun x hx hr=>?_⟩
    have yr : A.chart p x∈restActualExteriorOpen W.R := hR.trans_le hr
    rw [← (A.chart p).left_inv hx,sameN _ yr]
    exact R _ hr
  have levels := rest_mass_actual_lapse_superlevels_from_same_finite_end_cores A p W.R P N Nc
    outTrace (fun i=>(ends i).1) core
  obtain ⟨outer,outerN⟩ := rest_mass_lapse_atlas_has_true_outer_sequence_limit A N p L tail m adm W
    J.2.1 sameN n₀
  let i0 : I := Classical.choice inferInstance
  obtain ⟨inner,innerN⟩ := (P i0).actual_inner_trace_has_genuine_sequence N (ends i0).1 (deep i0)
  obtain ⟨φ,K₀,f,r,rR,outSep,outZero,outClosed,outOff,outS,outRange,outMono,outCover,outI,outF,limF⟩ :=
    rest_mass_actual_same_ADM_outer_deep_exhaustion_is_produced A N Q Cgraph dim p smooth
      L tail m adm W sameH sameN onEnd closedTail
  let a := fun (i : I) (n : ℕ)=>(P i).base+(n:ℝ)
  let u : ℕ→Option I→Y→ℝ := fun n i=>match i with
    | none=>φ n
    | some j=>(P j).exhaustionCut n
  let K : ℕ→Option I→Set Y := fun n i=>match i with
    | none=>K₀ n
    | some j=>{x | x∈(P j).U ∧ a j n≤(P j).σ x}
  let η : Option I→ℕ→Y→ℝ := fun i n=>match i with
    | none=>fun _=>0
    | some j=>(P j).bandCompanion n
  let E : Finset (Option I) := Finset.univ
  have G (i : I) := (P i).exhaustion_cutoff_geometry
  have cl (n : ℕ) (i : Option I) (_ : i∈E) : IsClosed (K n i) := by
    cases i with
    | none=> exact outClosed n
    | some i=> exact (G i).1 n
  have disj (n : ℕ) (i : Option I) (_ : i∈E) (j : Option I) (_ : j∈E) (ij : i≠j) :
      Disjoint (K n i) (K n j) := by
    cases i with
    | none =>
      cases j with
      | none=> exact False.elim (ij rfl)
      | some j=> exact (sepOuter j).mono (outSep n) (fun _ hx=>hx.1)
    | some i =>
      cases j with
      | none=> exact ((sepOuter i).mono (outSep n) (fun _ hx : _=>hx.1)).symm
      | some j=> exact (sepInner (fun h=>ij (congrArg some h))).mono (fun _ hx=>hx.1) (fun _ hx=>hx.1)
  have off (n : ℕ) (i : Option I) (_ : i∈E) (x : Y) (hx : x∉K n i) : u n i x=1 := by
    cases i with
    | none=> exact outOff n x hx
    | some i=> exact (G i).2.1 n x hx
  have ranges (n : ℕ) (i : Option I) (x : Y) : 0≤u n i x ∧ u n i x≤1 := by
    cases i with
    | none=> exact outRange n x
    | some i=> exact (G i).2.2.2.1 n x
  have mono (n k : ℕ) (nk : n≤k) (i : Option I) (x : Y) : u n i x≤u k i x := by
    cases i with
    | none=> exact outMono n k nk x
    | some i=> exact (G i).2.2.2.2.1 n k nk x
  have cover (i : Option I) (_ : i∈E) (x : Y) : ∃ n,u n i x=1 := by
    cases i with
    | none=> exact outCover x
    | some i=> exact (G i).2.2.2.2.2 x
  have oneSmooth (n : ℕ) (i : Option I) (_ : i∈E) : restActualSpatialWrittenSmooth A (u n i) := by
    cases i with
    | none=> exact outS n
    | some i=> exact (G i).2.2.1 n
  have pack (n : ℕ) : restActualSpatialWrittenSmooth A (fun x=>∏ i∈E,u n i x) ∧
      HasCompactSupport (fun x=>∏ i∈E,u n i x) := by
    let k := fun i=>a i n+1
    have k0 (i : I) : (P i).base≤k i := by
      dsimp [k,a]
      linarith only [Nat.cast_nonneg (α:=ℝ) n]
    let B := {x : Y | ¬(x∈(A.chart p).source ∧ r n≤‖A.chart p x‖) ∧
      ∀ i,¬ (x∈(P i).U ∧ k i≤(P i).σ x)}
    refine rest_mass_actual_finite_product_cutoff_smooth_and_compact E (u n) B (core (r n) (rR n) k k0)
      (oneSmooth n) (fun x h=>?_ )
    by_cases hs : x∈(A.chart p).source ∧ r n≤‖A.chart p x‖
    · exact ⟨none,Finset.mem_univ _,outZero n x hs.1 hs.2⟩
    · have hi : ∃ i,x∈(P i).U ∧ k i≤(P i).σ x := by
        by_contra c
        exact h ⟨hs,fun i z=>c ⟨i,z⟩⟩
      obtain ⟨i,hi⟩ := hi
      exact ⟨some i,Finset.mem_univ _,((P i).exhaustion_cut_zero_deep_and_local_const_off_band n).1
        x hi.1 hi.2⟩
  have pair (n : ℕ) (i : Option I) (_ : i∈E) : Integrable (D.pairing (u n i)) A.volume := by
    cases i with
    | none=> exact outI n
    | some i=> exact (P i).inner_pairing_integrable D n
  have E₁ (i : I) := (ends i).2 (P i).bandCompanion (fun n=>by simp)
  have E₂ (i : I) := (ends i).2 (P i).exhaustionCut (fun n=>by simp)
  refine rest_mass_actual_initial_original_graph_finite_ends_energy_and_positive_ADM_mass
    A N Q Cgraph dim compat E none (Finset.mem_univ _) u K cl disj off
    (fun n i x=>(ranges n i x).1) (fun n i x=>(ranges n i x).2) mono cover
    (fun n=>(pack n).1) (fun n=>(pack n).2) m f limF outer inner outerN innerN levels η
    ?_ ?_ ?_ pair outF ?_ ?_
  · intro i _ no n
    cases i with
    | none=> exact False.elim (no rfl)
    | some i=> exact ((P i).companion_is_smooth_and_compact n).1
  · intro i _ no n
    cases i with
    | none=> exact False.elim (no rfl)
    | some i=> exact ((P i).companion_is_smooth_and_compact n).2
  · intro i _ no n x
    cases i with
    | none=> exact False.elim (no rfl)
    | some i=> exact (P i).same_companion_equals_one_on_actual_cutoff_derivative n x
  · intro i _ no n
    cases i with
    | none=> exact False.elim (no rfl)
    | some i=> exact ⟨(E₁ i).1 n,(E₂ i).1 n⟩
  · intro i _ no
    cases i with
    | none=> exact False.elim (no rfl)
    | some i=> exact ⟨(E₁ i).2,(E₂ i).2⟩

#print axioms rest_mass_actual_positive_same_ADM_from_original_graph_and_real_ends
end
end EMClassification.Tod3.RestHarmonic
