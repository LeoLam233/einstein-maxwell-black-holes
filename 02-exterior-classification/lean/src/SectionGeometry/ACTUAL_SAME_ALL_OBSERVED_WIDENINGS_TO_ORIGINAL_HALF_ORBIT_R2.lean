import TOD4_S1_ACTUAL_SAME_OBSERVED_LIMIT_FROZEN_ROOM_GERM_R2
import TOD4_S1_ACTUAL_SAME_COMPACT_LIMIT_FINITE_OPEN_NATIVE_RETURN_COVER_R2
import TOD4_S1_ACTUAL_FINITE_NATIVE_ROUGH_LIMIT_TO_ORIGINAL_NORMALIZED_HALF_ORBIT_R3

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 1450000 in
/-- The same sequence of genuine wider unit trajectories and its
single compact physical observation limit give one complete
normalized original null half-orbit in the old cut closure. -/
theorem ClassificationInput.actualS1_original_compact_wider_observation_limit_produces_old_cut_orbit
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y)
    {I : Type*} [Fintype I] (p : I→M)
    (room : ∀ i,ActualS1OriginalFrozenClockRoom H V (p i)) (χ : I→M→ℝ)
    (SC : ∀ i,ContMDiff STModel 𝓘(ℝ) ∞ (χ i))
    (su : ∀ i,tsupport (χ i)⊆(room i).P)
    (K₀ K : Set M) (K₀c : IsCompact K₀) (Kc : IsCompact K) (KK : K₀⊆K)
    (KT : ∀ x∈K₀,H.g x (V x) (V x)<0)
    (cover : ∀ x∈K₀,∃ i,χ i x=1)
    (a : ℕ→ℝ→M) (b : ℝ→M) (B : Continuous b)
    (bK : ∀ s≥0,b s∈K₀)
    (old : ∀ s≥0,b s∈closure (range H.cut.inclusion))
    (aK : ∀ n s,a n s∈K)
    (C : NNReal) (δ : ℕ→ℝ) (δ0 : Tendsto δ atTop (𝓝 0))
    (L : LipschitzOnWith C (Tod4.actualS1FiniteCutoffObservation χ (fun i=>extChartAt STModel (p i))∘b) (Ici 0))
    (La : ∀ j : ℕ,∀ᶠ n in atTop,LipschitzOnWith C
      (Tod4.actualS1FiniteCutoffObservation χ (fun i=>extChartAt STModel (p i))∘a n) (Icc 0 (j:ℝ)))
    (conv : ∀ j : ℕ,∀ d>0,∀ᶠ n in atTop,∀ s∈Icc (0:ℝ) (j:ℝ),
       dist (Tod4.actualS1FiniteCutoffObservation χ (fun i=>extChartAt STModel (p i)) (a n s))
         (Tod4.actualS1FiniteCutoffObservation χ (fun i=>extChartAt STModel (p i)) (b s))<d)
    (J : ∀ j : ℕ,∀ᶠ n in atTop,0≤δ n ∧ ∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo (0:ℝ) (j:ℝ) →
      ∀ q : M,a n s∈(extChartAt STModel q).source→
        let w := (extChartAt STModel q)∘a n
        let u := deriv w s
        DifferentiableAt ℝ w s ∧ H.originalAuxiliaryNullMetric V q (w s) u u=1 ∧
          let G := Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g q) (w s)) (writtenTime V q (w s)) (δ n)
          G u u<0 ∧ G u (writtenTime V q (w s))<0) :
    ∃ c : ℝ→M×SpaceTimeModel,
      (∀ t≥0,(c t).1∈closure (range H.cut.inclusion)) ∧
      (∀ t≥0,H.OriginalNormalizedNullAt V c t) ∧
      (∀ t≥0,(⟨c t⟩ : OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase V K₀) := by
  let U := fun i=>{s : ℝ | 0<s ∧ 1/2<χ i (b s)}
  let e := fun i=>(extChartAt STModel (p i))∘b
  let m := fun i=>(room i).ε*(Real.sqrt (room i).b)⁻¹
  let K' := fun i=>(room i).K
  have m0 (i : I) : 0<m i := mul_pos (room i).ε0 (inv_pos.mpr (Real.sqrt_pos.mpr (room i).b0))
  have BC : ∀ s≥0,b s∈K := fun s S=>KK (bK s S)
  have cutSrc (i : I) : tsupport (χ i)⊆(extChartAt STModel (p i)).source := (su i).trans (room i).Ps
  obtain ⟨Uo,UC,US,UL⟩ := Tod4.actualS1_same_physical_observation_limit_has_finite_open_native_return_cover
    p χ SC cutSrc K₀ K₀c cover b B bK C L
  have into (i : I) : MapsTo (e i) (U i) (K' i) := by
    intro s S
    have F : b s∈(room i).P := su i (subset_tsupport _ (show b s∈support (χ i) from
      ne_of_gt ((by norm_num : (0:ℝ)<1/2).trans S.2)))
    exact ((room i).inside F).1
  have control (i : I) (t : ℝ) (T : t∈U i) :=
    H.actualS1_same_physical_observation_limit_uses_frozen_room V p room χ SC su K Kc a b B
      BC aK C δ δ0 L La conv J i t T.1 T.2
  have ae (i : I) : ∀ᵐ s ∂(volume : Measure ℝ),s∈U i →
      DifferentiableAt ℝ (e i) s ∧ ChartCausal (coordTensor H.g (p i))
        (writtenTime H.timeDirection (p i)) (e i s) (deriv (e i) s) := by
    obtain ⟨l,hl⟩ := UL i
    filter_upwards [Tod4.actualS1_same_native_chart_return_times_ae_differentiable (e i) (U i) (Uo i) l hl] with s sd S
    exact ⟨sd S,(control i s S).1 (sd S)⟩
  exact H.actualS1_original_finite_native_rough_limit_produces_true_unit_half_orbit V K₀ KT VS b B bK old
    p U Uo UC US K' into (fun i=>(room i).auxiliary.mono (room i).KO) UL
    (fun i=>(room i).ell) m (fun i=>(room i).a) (fun i=>(room i).b) m0
    (fun i=>(room i).a0) (fun i=>(room i).b0) (fun i s S u=>(room i).quad _ (into i S) u)
    (fun i t T=>(control i t T).2) ae

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_compact_wider_observation_limit_produces_old_cut_orbit

