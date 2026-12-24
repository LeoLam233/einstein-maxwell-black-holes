import C30RSeatSpin.OriginalPhysicalTheTrueContactGapsAloneSelectTheSameLateGraphAndItsActualFutureTemporalClockOnTheNearbyCore
import C30RSeatSpin.OriginalPhysicalTheOneLatePhysicalComparisonClockPaysItsUniformNativeJetReserveOnEveryTrueCompactCofinalTileR2

/-! Select the actual late reference before weighting the moving
graphs. Its true contact pressures pay a genuinely compact common
parameter band (containing this actual late index and the limit),
and every finite-tile reserve is obtained there in the original
physical atlas. -/

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S I : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [Fintype I]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- From the same actual contact inequalities and a real future
seed on each native graph, select one particular late reference
and get both its strict temporal band and complete fixed weighted
reserves. The band can include the genuine endpoint zero. -/
theorem c30rTod2_the_same_actual_positive_contact_sequence_pays_the_fixed_comparison_clock_and_all_original_compact_tile_reserves
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (T : M→ℝ) (TS : ContMDiffOn STModel RModel ∞ T H.outside)
    (TR : ∀ a q,T (D.product (a,q)).val=a)
    (TP : ∀ (q:H.actualOutsideOpen) v,FutureCausal H.g H.timeDirection q.val v→
      0<(show ℝ from mfderiv STModel RModel T q.val v))
    (p : I→C30RBase H) (K : I→Set SpaceTimeModel) (Kc : ∀ i,IsCompact (K i))
    (src : ∀ i z,z∈K i→c30rInsideSource H (p i) z)
    (f : ∀ i z,z∈K i→c30rOriginalF H (c30rSourceRoom D (p i) z)<1)
    (δ : ℝ) (δ₀ : 0≤δ) (t : ℕ→ℝ) (s : ℝ)
    (SJ : s∈Icc δ (1:ℝ)) (s₁ : s<1) (conv : Tendsto t atTop (𝓝 s))
    (w : ℕ→I→SpaceModel→ℝ) (r : ℕ) (param : ∀ n≥r,t n∈Icc δ (1:ℝ))
    (V : I→Set SpaceModel) (Vo : ∀ i,IsOpen (V i))
    (X : ∀ i z,z∈K i→(actualAxisRepack z).2∈V i)
    (reg : ∀ n≥r,∀ i,ContDiffOn ℝ ∞ (w n i) (V i))
    (gap : ∀ n≥r,∀ i z,z∈K i→
      let P := stationaryGraphPressure (c30rGSharpFromOriginal D Q (p i) (t n)) (c30rHeightSlope (w n i)) z
      0<P ∧ 0≤(1+t n)^4/4-(1-(t n)^2)*(c30rSourceL D Q (p i) (t n) z)^((2:ℝ)/3)/P)
    (seed : ∀ n≥r,∀ i z,z∈K i→∀ c : ℝ,∀ X:SpaceTimeModel,∀ a:ℝ,0<a→
      mfderiv STModel STModel (c30rSourceRoom D (p i)) z X=a • H.timeDirection (c30rSourceRoom D (p i) z) →
      0<fderiv ℝ (c30rTod5TrueComparisonClock (w n i) c) z X) :
    ∃ n≥r,∃ J : Set ℝ,IsCompact J ∧ s∈J ∧ t n∈J ∧ (∀ᶠ j in atTop,t j∈J) ∧
      J⊆Icc δ 1 ∧
      (∀ i z,z∈K i→∃ v : SpaceModel,∃ a : ℝ,0<a ∧
        let X := actualAxisRepack.symm ((1:ℝ),v)
        mfderiv STModel STModel (c30rSourceRoom D (p i)) z X=a • H.timeDirection (c30rSourceRoom D (p i) z) ∧
        ∀ c : ℝ,0<fderiv ℝ (c30rTod5TrueComparisonClock (w n i) c) z X) ∧
      ∀ c : ℝ,∃ a b C L : ℝ,0≤a ∧ 0≤b ∧ 0≤C ∧ 0<L ∧
        ∀ i q z,q∈J→z∈K i→C30RLead14OriginalWeightedReserve (c30rGSharpFromOriginal D Q (p i) q)
          (c30rTod5TrueComparisonClock (w n i) c) z a b C L := by
  have diff (n : ℕ) (N : n≥r) (i : I) (z : SpaceTimeModel) (Z : z∈K i) :
      DifferentiableAt ℝ (w n i) (actualAxisRepack z).2 :=
    ((reg n N i).contDiffAt ((Vo i).mem_nhds (X i z Z))).differentiableAt (by simp)
  have f₀ (i : I) (z : SpaceTimeModel) (Z : z∈K i) :
      -H.g (c30rSourceRoom D (p i) z) (H.T (c30rSourceRoom D (p i) z)) (H.T (c30rSourceRoom D (p i) z))<1 :=
    f i z Z
  obtain ⟨n,N,ε,ep,near,ℓ,Lp,clock⟩ :=
    c30rTod2_the_actual_contact_gaps_select_one_uniformly_temporal_future_clock_of_one_same_late_original_graph_before_any_moving_angle_estimate
      D Q T TS TR TP p K Kc src f₀ δ δ₀ t s (δ₀.trans SJ.1) s₁ conv w r param diff gap seed
  let ρ := (|t n-s|+ε)/2
  have pρ : 0<ρ := by dsimp only [ρ]; linarith only [abs_nonneg (t n-s),ep]
  have wρ : ρ<ε := by dsimp only [ρ]; linarith only [near]
  have nρ : |t n-s|<ρ := by dsimp only [ρ]; linarith only [near]
  let J : Set ℝ := Icc δ 1∩Icc (s-ρ) (s+ρ)
  have Jc : IsCompact J := (isCompact_Icc : IsCompact (Icc δ 1)).inter_right isClosed_Icc
  have sJ : s∈J := ⟨SJ,by exact ⟨by linarith only [pρ],by linarith only [pρ]⟩⟩
  have nJ : t n∈J := by
    have v := abs_lt.mp nρ
    exact ⟨param n N,⟨by linarith only [v.1],by linarith only [v.2]⟩⟩
  have U : Ioo (s-ρ) (s+ρ)∈𝓝 s := Ioo_mem_nhds
    (by linarith only [pρ]) (by linarith only [pρ])
  have ev : ∀ᶠ j in atTop,t j∈J := by
    filter_upwards [eventually_ge_atTop r,conv.eventually U] with j jR jU
    exact ⟨param j jR,jU.1.le,jU.2.le⟩
  have sub (a : ℝ) (A : a∈J) : a∈Icc δ 1∩Ioo (s-ε) (s+ε) := by
    exact ⟨A.1,⟨lt_of_lt_of_le (by linarith only [wρ]) A.2.1,
      lt_of_le_of_lt A.2.2 (by linarith only [wρ])⟩⟩
  refine ⟨n,N,J,Jc,sJ,nJ,ev,inter_subset_left,?_,?_⟩
  · intro i z Z
    obtain ⟨v,a,ap,ph,clk⟩ := clock i z Z
    exact ⟨v,a,ap,ph,fun c=>(clk c s (sub s sJ)).2⟩
  · intro c
    let K' (i : I) := J×ˢK i
    have kc (i : I) : IsCompact (K' i) := Jc.prod (Kc i)
    have tm (i : I) (z : ℝ×SpaceTimeModel) (Z : z∈K' i) :
        0<graphActualClockSquare (c30rGSharpFromOriginal D Q (p i) z.1)
          (c30rTod5TrueComparisonClock (w n i) c) z.2 := by
      obtain ⟨_,_,_,_,clk⟩ := clock i z.2 Z.2
      exact Lp.trans_le (clk c z.1 (sub z.1 Z.1)).1
    obtain ⟨a,b,C,L,a0,b0,C0,L0,prices⟩ :=
      c30rTod2_one_same_late_physical_clock_and_its_compact_original_tiles_pay_the_complete_common_weighted_reserve_before_any_filling_transport
        D Q p (w n) c V Vo (reg n N) K' kc (fun i z Z=>src i z.2 Z.2)
        (fun i z Z=>⟨δ₀.trans Z.1.1.1,Z.1.1.2⟩) (fun i z Z=>f i z.2 Z.2)
        (fun i z Z=>X i z.2 Z.2) tm
    exact ⟨a,b,C,L,a0,b0,C0,L0,fun i q z Q₀ Z=>prices i (q,z) ⟨Q₀,Z⟩⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_same_actual_positive_contact_sequence_pays_the_fixed_comparison_clock_and_all_original_compact_tile_reserves
