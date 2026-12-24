import TOD4_S1_ACTUAL_ORIGINAL_COMPACT_LACK_OF_ORBITS_BOUNDS_WIDER_UNIT_WORDS_R3
import TOD4_S1_ACTUAL_SMOOTH_PHYSICAL_FUTURE_OBSERVER_FROM_ORIGINAL_COMPACT_R3
import TOD4_S1_ACTUAL_ORIGINAL_TRUNCATED_CUT_AMBIENT_CORE_RECEIPT_R2
import TOD6_HORIZON_ACTUAL_ORIGINAL_CUT_NO_COMPACT_ORBIT_REDUCTION

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- This is the exact remaining geometric interface for the compact
length part of §4: the same original physical closed compact cut
only asks for the two ordinary sheet exclusions and the corner
spacelike germ. Its smooth observer is produced, not assumed. -/
structure ActualS1OriginalNoOrbitBranchData
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (K : Set M) : Prop where
  futureBranch : ∀ W : Set M,IsCompact W→W⊆sliceEdge (range H.cut.inclusion)→W⊆H.Hplus→
    ∀ c : ℝ→M×SpaceTimeModel,(∀ t,(c t).1∈W) →
      (∀ t,(⟨c t⟩ : OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase V K) →
      (∀ t,H.OriginalNormalizedNullAt V c t)→False
  pastBranch : ∀ W : Set M,IsCompact W→W⊆sliceEdge (range H.cut.inclusion)→W⊆H.Hminus→
    ∀ c : ℝ→M×SpaceTimeModel,(∀ t,(c t).1∈W) →
      (∀ t,(⟨c t⟩ : OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase V K) →
      (∀ t,H.OriginalNormalizedNullAt V c t)→False
  cornerBranch : ∀ c : ℝ→M×SpaceTimeModel,(∀ t,(c t).1∈H.HplusClosed∩H.HminusClosed) →
      (∀ t,H.OriginalNormalizedNullAt V c t) →
      ∃ (ι : HorizonPhysicalScreen→M) (w : ℝ→HorizonPhysicalScreen),
        DifferentiableAt ℝ w 0 ∧ MDifferentiableAt 𝓘(ℝ,HorizonPhysicalScreen) STModel ι (w 0) ∧
        (∀ v : TVec (ι (w 0)),v∈LinearMap.range
          (mfderiv 𝓘(ℝ,HorizonPhysicalScreen) STModel ι (w 0)).toLinearMap →
          v≠0→0<H.g (ι (w 0)) v v) ∧
        (Prod.fst∘c)=ᶠ[𝓝 (0:ℝ)](ι∘w)

set_option maxHeartbeats 1300000 in
theorem ClassificationInput.actualS1_original_compact_positive_widening_from_same_three_physical_branches
    (H : ClassificationInput (M:=M) (S:=S)) (K₀ : Set M) (KC : IsCompact K₀)
    (old : K₀⊆closure (range H.cut.inclusion)) (side : K₀⊆closure H.outside)
    (U : Set M) (Uo : IsOpen U) (KU : K₀⊆U)
    (branches : ∀ (V : (x : M)→TVec x),
      (∀ p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime V p) z) →
      (∀ x∈K₀,FutureTimelike H.g H.timeDirection x (V x)) →
      ActualS1OriginalNoOrbitBranchData H V K₀) :
    ∃ (K Z : Set M) (V : (x : M)→TVec x),∃ ε>0,∃ B : ℝ,
      IsCompact K ∧ K⊆U ∧ IsCompact Z ∧ K₀⊆interior Z ∧ Z⊆K ∧
      (∀ p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime V p) z) ∧
      (∀ x∈K,FutureTimelike H.g H.timeDirection x (V x)) ∧
      ∀ W : ActualS1WidenedFiniteUnitWord H V ε K,
        MapsTo W.curve (Icc (0:ℝ) (W.t W.n)) Z→W.t W.n<B := by
  obtain ⟨K,KC',Kinside,KK⟩ := Tod4.actualS1_same_original_compact_piece_has_ambient_compact_neighborhood
    K₀ U KC Uo KU
  obtain ⟨V,VS,VF⟩ := H.actualS1_original_compact_produces_own_smooth_future_observer K KC'
  have VF' : ∀ x∈K₀,FutureTimelike H.g H.timeDirection x (V x) := fun x X=>VF x (interior_subset (Kinside X))
  have br := branches V VS VF'
  have bad : ¬∃ c : ℝ→M×SpaceTimeModel,
      (∀ t≥0,(c t).1∈closure (range H.cut.inclusion)) ∧ (∀ t≥0,H.OriginalNormalizedNullAt V c t) ∧
      (∀ t≥0,(⟨c t⟩ : OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase V K₀) := by
    rintro ⟨c,C,N,P⟩
    apply H.original_cut_no_compact_normalized_orbit_of_branch_exclusion V K₀ KC VS (fun x X=>(VF' x X).1)
      c (fun t T=>N t T.le) P (fun t T=>C t T.le) ?_ br.futureBranch br.pastBranch br.cornerBranch
    intro t T
    exact side (P t T.le).1
  obtain ⟨Z,e,ep,B,ZC,Zin,ZK,L⟩ :=
    H.actualS1_no_old_cut_normalized_orbit_bounds_same_wider_unit_words V VS K₀ K KC KC' Kinside VF old bad
  exact ⟨K,Z,V,e,ep,B,KC',KK,ZC,Zin,ZK,VS,VF,L⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_compact_positive_widening_from_same_three_physical_branches

