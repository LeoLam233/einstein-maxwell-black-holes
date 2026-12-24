import TOD4_S1_ACTUAL_AMBIENT_COMPACT_REDUCTION_TO_ORIGINAL_THREE_BRANCHES_R3
import TOD4_TOD5_S1_ACTUAL_COMPLETE_ORIGINAL_NORMALIZED_PHASE_CANNOT_STAY_IN_THE_AMBIENT_DOUBLE_STRATUM_R4

open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- The only remaining inputs to the true compact widening
argument are the genuinely ordinary original phase
contradictions. The double-stratum branch is discharged
directly on the physical phase, before any lift is supplied. -/
structure ActualS1OriginalTwoOrdinaryNoOrbitBranches
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (K : Set M) : Prop where
  future : ∀ W : Set M,IsCompact W→W⊆sliceEdge (range H.cut.inclusion)→W⊆H.Hplus→
    ∀ c : ℝ→M×SpaceTimeModel,(∀ t,(c t).1∈W) →
      (∀ t,(⟨c t⟩ : OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase V K) →
      (∀ t,H.OriginalNormalizedNullAt V c t)→False
  past : ∀ W : Set M,IsCompact W→W⊆sliceEdge (range H.cut.inclusion)→W⊆H.Hminus→
    ∀ c : ℝ→M×SpaceTimeModel,(∀ t,(c t).1∈W) →
      (∀ t,(⟨c t⟩ : OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase V K) →
      (∀ t,H.OriginalNormalizedNullAt V c t)→False

set_option maxHeartbeats 1800000 in
theorem ClassificationInput.actualS1_original_compact_positive_widening_needs_only_ordinary_phase_exclusions
    (H : ClassificationInput (M:=M) (S:=S)) (K₀ : Set M) (KC : IsCompact K₀)
    (old : K₀⊆closure (range H.cut.inclusion)) (side : K₀⊆closure H.outside)
    (U : Set M) (Uo : IsOpen U) (KU : K₀⊆U)
    (branches : ∀ (V : (x : M)→TVec x),
      (∀ p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime V p) z) →
      (∀ x∈K₀,FutureTimelike H.g H.timeDirection x (V x)) →
      ActualS1OriginalTwoOrdinaryNoOrbitBranches H V K₀) :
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
    have ext (t : ℝ) (T : 0<t) : (c t).1∈closure H.outside := side (P t T.le).1
    obtain ⟨W,hW,hE,hCase,d,hd,hUnit,hN⟩ :=
      H.original_cut_complete_limit_ordinary_or_corner V K₀ KC VS (fun x X=>(VF' x X).1)
        c (fun t T=>N t T.le) P (fun t T=>C t T.le) ext
    rcases hCase with f|p|both
    · exact br.future W hW hE f d hd hUnit hN
    · exact br.past W hW hE p d hd hUnit hN
    · exact H.actualS1_complete_normalized_phase_cannot_live_in_the_ambient_original_double_stratum
        V K₀ side d hN hUnit (fun t=>both (hd t))
  obtain ⟨Z,e,ep,B,ZC,Zin,ZK,L⟩ :=
    H.actualS1_no_old_cut_normalized_orbit_bounds_same_wider_unit_words V VS K₀ K KC KC' Kinside VF old bad
  exact ⟨K,Z,V,e,ep,B,KC',KK,ZC,Zin,ZK,VS,VF,L⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_compact_positive_widening_needs_only_ordinary_phase_exclusions
