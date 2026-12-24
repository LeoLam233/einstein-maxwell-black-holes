import C30RSeatSpin.OriginalPhysicalTheSameLatePhysicalGraphPaysItsOwnFutureComparisonClockThroughoutOneTrueSharpBandR2
import C30RSeatSpin.OriginalPhysicalTheSameRetainedCompactCorePaysItsOwnSourceNormalizationAndUniformContactPressureR2

/-! The compact continuation reference is selected on the actual
retained stationary rooms directly from the true weighted contact
inequality. A lower pressure bound for the moving graphs is derived,
not supplied in addition to their actual positive pressure and signed
contact value. The future reference direction remains the original one. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.SpinClifford Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S I : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [Fintype I]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- Keep the index of the one real late reference height *inside*
its temporal parameter neighborhood. Its present graph orientation
seeds the entire nearby physical parameter interval. The real
affine future observation column is therefore admitted by the
same comparison clock at the limiting genuine event, even in an
ergoregion, and on every protected original room. -/
theorem c30rTod2_the_actual_contact_gaps_select_one_uniformly_temporal_future_clock_of_one_same_late_original_graph_before_any_moving_angle_estimate
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (T : M→ℝ) (TS : ContMDiffOn STModel RModel ∞ T H.outside)
    (TR : ∀ a q,T (D.product (a,q)).val=a)
    (TP : ∀ (q:H.actualOutsideOpen) v,FutureCausal H.g H.timeDirection q.val v→
      0<(show ℝ from mfderiv STModel RModel T q.val v))
    (p : I→C30RBase H) (K : I→Set SpaceTimeModel) (Kc : ∀ i,IsCompact (K i))
    (src : ∀ i z,z∈K i→c30rInsideSource H (p i) z)
    (f1 : ∀ i z,z∈K i→
      -H.g (c30rSourceRoom D (p i) z) (H.T (c30rSourceRoom D (p i) z)) (H.T (c30rSourceRoom D (p i) z))<1)
    (δ : ℝ) (δ₀ : 0≤δ) (t : ℕ→ℝ) (s₀ : ℝ) (s₀p : 0≤s₀) (s₀1 : s₀<1)
    (L : Tendsto t atTop (𝓝 s₀))
    (w : ℕ→I→SpaceModel→ℝ) (r : ℕ)
    (param : ∀ n≥r,t n∈Icc δ (1:ℝ))
    (diff : ∀ n≥r,∀ i z,z∈K i→DifferentiableAt ℝ (w n i) (actualAxisRepack z).2)
    (gap : ∀ n≥r,∀ i z,z∈K i→
      let P := stationaryGraphPressure (c30rGSharpFromOriginal D Q (p i) (t n)) (c30rHeightSlope (w n i)) z
      0<P ∧ 0≤(1+t n)^4/4-(1-(t n)^2)*(c30rSourceL D Q (p i) (t n) z)^((2:ℝ)/3)/P)
    (seed : ∀ n≥r,∀ i z,z∈K i→∀ c : ℝ,∀ X:SpaceTimeModel,∀ a:ℝ,0<a→
      mfderiv STModel STModel (c30rSourceRoom D (p i)) z X=a • H.timeDirection (c30rSourceRoom D (p i) z) →
      0<fderiv ℝ (c30rTod5TrueComparisonClock (w n i) c) z X) :
    ∃ n≥r,∃ ε>0,|t n-s₀|<ε ∧ ∃ u>0,
      let J := Icc δ (1:ℝ)∩Ioo (s₀-ε) (s₀+ε)
      ∀ i z,z∈K i→∃ v:SpaceModel,∃ d:ℝ,0<d ∧
        let X := actualAxisRepack.symm ((1:ℝ),v)
        mfderiv STModel STModel (c30rSourceRoom D (p i)) z X=d • H.timeDirection (c30rSourceRoom D (p i) z) ∧
        ∀ c a,a∈J→
          let σ := c30rTod5TrueComparisonClock (w n i) c
          u≤graphActualClockSquare (c30rGSharpFromOriginal D Q (p i) a) σ z ∧
          0<fderiv ℝ σ z X := by
  let b := (s₀+1)/2
  have b₀ : 0≤b := by dsimp only [b];linarith only [s₀p]
  have b₁ : b<1 := by dsimp only [b];linarith only [s₀1]
  have below : s₀<b := by dsimp only [b];linarith only [s₀1]
  have ev : ∀ᶠ n in atTop,t n<b := L.eventually (Iio_mem_nhds below)
  obtain ⟨r₀,late⟩ := eventually_atTop.1 ev
  let m := max r r₀
  have old (n:ℕ) (hn:m≤n) : r≤n := (le_max_left _ _).trans hn
  have sb (n:ℕ) (hn:m≤n) : t n∈Icc (0:ℝ) b :=
    ⟨δ₀.trans (param n (old n hn)).1,(late n ((le_max_right _ _).trans hn)).le⟩
  obtain ⟨c,cp,margin⟩ :=
    c30rTod2_the_nonnegative_weighted_contact_of_each_actual_native_graph_pays_one_true_pressure_floor_across_all_its_fixed_retained_core_rooms
      D Q p K Kc src f1 b b₀ b₁
  have floor (n:ℕ) (hn:m≤n) (i:I) (z:SpaceTimeModel) (hz:z∈K i) :
      c≤stationaryGraphPressure (c30rGSharpFromOriginal D Q (p i) (t n)) (c30rHeightSlope (w n i)) z := by
    obtain ⟨pp,g⟩:=gap n (old n hn) i z hz
    exact margin i z hz (t n) (sb n hn) _ pp g
  obtain ⟨n,hn,ε,ep,near,u,up,ref⟩ :=
    c30rTod2_the_same_late_actual_graph_pays_one_true_nearby_temporal_clock_and_its_original_future_sign_without_an_external_affine_column
      D Q T TS TR TP p K Kc src f1 δ δ₀ t s₀ L w c cp m
      (fun n hn=>param n (old n hn)) (fun n hn=>diff n (old n hn)) floor (fun n hn=>seed n (old n hn))
  exact ⟨n,old n hn,ε,ep,near,u,up,ref⟩

#print axioms c30rTod2_the_actual_contact_gaps_select_one_uniformly_temporal_future_clock_of_one_same_late_original_graph_before_any_moving_angle_estimate
end
end EMClassification.Tod4
