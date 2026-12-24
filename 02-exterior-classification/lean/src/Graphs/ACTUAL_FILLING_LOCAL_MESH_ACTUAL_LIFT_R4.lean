import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_CORE_CUBE_PRICE_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_CUBE_FINITE_PROJECTOR_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_CUBE_L2_RESTRICT_R3
import TOD4_GRAPH_ACTUAL_FILLING_COMPACT_SUBSET_IN_REAL_CUBE
import TOD4_GRAPH_ACTUAL_FILLING_PHYSICAL_PARTITION_READ_R4

/-! Actual local finite-rank approximants are carried from a
true fixed cube back to the native compact filling. Their
reconstruction is precisely the same square-partition piece of
the original height. Both changes of measure retain their actual
a.e. readings and bounded linear returns. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinCompactness
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [Fintype ι]

set_option maxHeartbeats 1100000 in
theorem actualFilling_same_native_local_mesh_and_physical_return
    {I : Type*} (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (p : ι→B)
    (he : ∀ j,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart (p j)).symm (A.chart (p j)).target)
    (β : ι→B→ℝ) (βC : ∀ j,ContMDiff CutModel 𝓘(ℝ) ∞ (β j))
    (βS : ∀ j,tsupport (β j)⊆(A.chart (p j)).source)
    (k : ι) (K : Set B) (Kc : IsCompact K) (Kn : K.Nonempty)
    (Ks : K⊆(A.chart (p k)).source) (KK : tsupport (β k)⊆K)
    (u : I→B→ℝ) (U : ∀ i,ContMDiff CutModel 𝓘(ℝ) ∞ (u i))
    (L : ℝ) (L0 : 0≤L)
    (bound : ∀ j,let W := actualFillingWeightedGradient (fun k=>A.chart (p k)) β (u j)
      (∫ x,(u j x)^2 ∂A.volume)+(∫ x,‖W x‖^2 ∂A.volume)≤L) :
    ∃ R : Set CubePoint,∃ v : I→RealL2 (cubeLebesgue.restrict R),
      ∃ S : RealL2 (cubeLebesgue.restrict R)→L[ℝ] Lp ℝ 2 A.volume,
        (∀ j,(S (v j):B→ℝ)=ᵐ[A.volume] fun x=>(β k x)^2*u j x) ∧
        ∀ δ>0,∃ M : Submodule ℝ (RealL2 (cubeLebesgue.restrict R)),∃ _ : FiniteDimensional ℝ M,
          ∀ j,∃ y : M,‖v j-(y:RealL2 _)‖≤δ := by
  classical
  let e := A.chart (p k)
  let T := e '' K
  let f := fun j=>actualFillingWriteCompactChart e (β k*u j)
  let Q := actualSpaceCubeCL
  let μ := A.volume
  let ν := (volume : Measure SpaceModel).restrict T
  have Tc : IsCompact T := Kc.image_of_continuousOn (e.continuousOn.mono Ks)
  obtain ⟨a,b,c,r,r0,Tr⟩ := actualFilling_true_cube_contains_same_compact_image T Tc
  let R := cubeCell a b c r
  let η := cubeLebesgue.restrict R
  have RM : MeasurableSet R := (measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc
  have TM : MeasurableSet T := Tc.isClosed.measurableSet
  obtain ⟨sm,C,hC,P⟩ := actualFilling_native_written_chart_family_one_uniform_energy
    A p he β βC βS k K Kc Kn Ks KK u U L L0 bound
  obtain ⟨v,vH,approx⟩ := actualFilling_native_cube_finite_rank_for_original_written_family
    a b c r r0 f (fun j=>(sm j).1) (fun j=>(sm j).2) C hC P
  obtain ⟨J,JH⟩ := actualFilling_native_L2_read_from_same_cube R RM T Tr
  obtain ⟨m,hB⟩ := isCompact_univ.exists_bound_of_continuousOn (βC k).continuous.continuousOn
  let M := max m 0
  have bB (x : B) : |β k x|≤M :=
    (by simpa only [Real.norm_eq_abs] using hB x (mem_univ x) : |β k x|≤m).trans (le_max_left _ _)
  obtain ⟨G,GH⟩ := actualFilling_physical_chart_bounded_weighted_L2_lift A (p k) K Kc Kn Ks
    (β k) (βC k).continuous.measurable M (le_max_right _ _) bB
  let S := G.comp J
  refine ⟨R,v,S,?_,approx⟩
  intro j
  have N := actual_spaceCubeEquiv_preserves_cube_restrict R RM
  have hN := N.quasiMeasurePreserving.ae_eq_comp (vH j)
  have mv : ν≤(volume : Measure SpaceModel).restrict (actualSpaceCubeEquiv ⁻¹' R) :=
    Measure.restrict_mono Tr le_rfl
  have fH : (fun y=>v j (Q y))=ᵐ[ν] f j := by
    have h := hN.filter_mono (Measure.absolutelyContinuous_of_le mv).ae_le
    simpa only [Function.comp_def,Q,actual_spaceCubeEquiv_sameCL,actualSpaceCubeCL.symm_apply_apply] using h
  have X : (J (v j):SpaceModel→ℝ)=ᵐ[ν] fun y=>β k (e.symm y)*u j (e.symm y) := by
    refine ((JH (v j)).trans fH).trans ?_
    filter_upwards [ae_restrict_mem TM] with y hy
    have ht : y∈e.target := by
      obtain ⟨x,hx,rfl⟩ := hy
      exact e.map_source (Ks hx)
    exact piecewise_eq_of_mem _ _ _ ht
  have V := actualFilling_physical_compact_chart_AE_lifts_back A (p k) K Kc Kn Ks _ _ X
  filter_upwards [GH (J (v j)),V] with x z q
  change G (J (v j)) x=(β k x)^2*u j x
  rw [z,q]
  by_cases ht : x∈K
  · rw [indicator_of_mem ht,e.left_inv (Ks ht)]
    ring
  · rw [indicator_of_notMem ht,image_eq_zero_of_notMem_tsupport (fun v=>ht (KK v))]
    ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_native_local_mesh_and_physical_return