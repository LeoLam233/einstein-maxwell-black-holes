import TOD4_TOD5_S1_ACTUAL_AMBIENT_DOUBLE_STRATUM_HAS_AT_MOST_TWO_CLOSED_NATIVE_STRICT_PIECES_NEAR_EACH_EVENT
import TOD6_HORIZON_ACTUAL_ORIGINAL_UNIT_NULL_NO_SPACELIKE_CORNER_R3

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The true unit null velocity cannot be tangent to a strict
conormal germ for the same physical phase curve. -/
theorem ClassificationInput.actualS1_true_normalized_null_phase_cannot_remain_in_strict_native_conormal
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (K G : Set M) (c : ℝ→M×SpaceTimeModel) (t : ℝ)
    (hc : H.OriginalNormalizedNullAt V c t)
    (uc : (⟨c t⟩ : OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase V K)
    (S : ActualS1StrictConormalGerm H G (c t).1)
    (stay : ∀ᶠ s in 𝓝 t,(c s).1∈G) : False := by
  obtain ⟨p,U,d,Uo,T,dom,strict⟩ := S
  let e := extChartAt STModel p
  let x := Prod.fst∘c
  let v := chartForward p (x t) (c t).2
  have Pt : x t∈e.source := dom T
  have Der : HasDerivAt (e∘x) v t := by
    apply (ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel).hasFDerivAt.comp_hasDerivAt t
      (hc.2 p Pt)
  have Cv : ChartCausal (coordTensor H.g p) (writtenTime H.timeDirection p) (e (x t)) v := by
    apply (chartCausal_iff H.g H.timeDirection p (e (x t)) (e.map_source Pt) _).mpr
    change FutureCausal H.g H.timeDirection (e.symm (e (x t))) _
    rw [e.left_inv Pt]
    let k : TVec (x t) := (c t).2
    change FutureCausal H.g H.timeDirection (x t) (chartBackward p (x t) (chartForward p (x t) k))
    rw [chartBackward_forward p (x t) Pt k]
    exact H.original_aux_unit_null_physical_phase_future V K ⟨c t⟩ uc
  have C := strict _ T stay.self_of_nhds
  have dx : HasDerivAt (d∘e∘x) (fderiv ℝ d (e (x t)) v) t :=
    C.2.1.hasFDerivAt.comp_hasDerivAt t Der
  have zero : (fun _ : ℝ=>(0:ℝ))=ᶠ[𝓝 t]d∘e∘x := by
    filter_upwards [hc.1.eventually (Uo.eventually_mem T),stay] with s U G
    exact (strict _ U G).1.symm
  exact (C.2.2 v Cv) ((dx.congr_of_eventuallyEq zero).unique (hasDerivAt_const t (0:ℝ)))

variable [MeasurableSpace M] [BorelSpace M]

/-- An ambient whole normalized null orbit in the original
double stratum is impossible even without a supplied continuous
choice of its separated side. In a true local two-piece cover,
it either stays in the first closed piece or has an open time
interval in the second. Both have genuine strict conormals. -/
theorem ClassificationInput.actualS1_complete_normalized_phase_cannot_live_in_the_ambient_original_double_stratum
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (K : Set M) (Kout : K⊆closure H.outside) (c : ℝ→M×SpaceTimeModel)
    (chart : ∀ t,H.OriginalNormalizedNullAt V c t)
    (unit : ∀ t,(⟨c t⟩ : OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase V K)
    (double : ∀ t,(c t).1∈H.HplusClosed∩H.HminusClosed) : False := by
  let x := Prod.fst∘c
  obtain ⟨A,B,Ac,_Bc,E⟩ := H.actualS1_ambient_double_stratum_near_exterior_has_two_closed_strict_pieces
    (Kout (unit 0).1) (double 0).1 (double 0).2
  obtain ⟨U,UE,Uo,U0⟩ := _root_.mem_nhds_iff.mp E
  have xc : Continuous x := continuous_iff_continuousAt.mpr (fun t=>(chart t).1)
  let J := x ⁻¹' U
  have Jo : IsOpen J := Uo.preimage xc
  have J0 : (0:ℝ)∈J := U0
  by_cases full : ∀ t∈J,x t∈A
  · have N : ∀ᶠ t in 𝓝 (0:ℝ),x t∈A := (Jo.eventually_mem J0).mono full
    exact H.actualS1_true_normalized_null_phase_cannot_remain_in_strict_native_conormal V K A c 0
      (chart 0) (unit 0) ((UE U0).2.1 (full 0 J0)) N
  · have E : ∃ t,t∈J ∧ x t∉A := by
      by_contra no
      apply full
      intro t T
      by_contra N
      exact no ⟨t,T,N⟩
    obtain ⟨t,T,N⟩ := E
    have b (s : ℝ) (S : s∈J) (Q : x s∉A) : x s∈B :=
      ((UE S).1 ⟨Kout (unit s).1,double s⟩).resolve_left Q
    have R : ∀ᶠ s in 𝓝 t,x s∈B := by
      filter_upwards [Jo.eventually_mem T,(xc.continuousAt.tendsto.eventually
        (Ac.isOpen_compl.eventually_mem N))] with s S Q
      exact b s S Q
    exact H.actualS1_true_normalized_null_phase_cannot_remain_in_strict_native_conormal V K B c t
      (chart t) (unit t) ((UE T).2.2 (b t T N)) R

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_true_normalized_null_phase_cannot_remain_in_strict_native_conormal
#print axioms EMClassification.ClassificationInput.actualS1_complete_normalized_phase_cannot_live_in_the_ambient_original_double_stratum
