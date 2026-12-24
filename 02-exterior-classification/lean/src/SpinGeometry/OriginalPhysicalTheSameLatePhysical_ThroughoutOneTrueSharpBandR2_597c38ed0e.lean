import C30RSeatSpin.OriginalPhysicalTheSameRetainedSourceHasItsOwnTrueFutureAffineColumnThroughoutTheClosedSharpFamilyR4
import C30RTod5OneLateTrueGraphMakesItsOwnTemporalClockAcrossTheWholeCompactSharpFamilyR5
import C30RTod5TheSameRetainedReferenceClockKeepsItsFutureSignOnTheActualSharpParameterBandR3

/-! One late true graph gives a temporal comparison clock on a whole
nearby sharp band. Its future sign uses the original spacetime time
direction, read in the very same stationary chart, not an externally
chosen parameter-dependent affine vector. -/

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
theorem c30rTod2_the_same_late_actual_graph_pays_one_true_nearby_temporal_clock_and_its_original_future_sign_without_an_external_affine_column
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (T : M→ℝ) (TS : ContMDiffOn STModel RModel ∞ T H.outside)
    (TR : ∀ a q,T (D.product (a,q)).val=a)
    (TP : ∀ (q:H.actualOutsideOpen) v,FutureCausal H.g H.timeDirection q.val v→
      0<(show ℝ from mfderiv STModel RModel T q.val v))
    (p : I→C30RBase H) (K : I→Set SpaceTimeModel) (Kc : ∀ i,IsCompact (K i))
    (src : ∀ i z,z∈K i→c30rInsideSource H (p i) z)
    (f1 : ∀ i z,z∈K i→
      -H.g (c30rSourceRoom D (p i) z) (H.T (c30rSourceRoom D (p i) z)) (H.T (c30rSourceRoom D (p i) z))<1)
    (δ : ℝ) (δ₀ : 0≤δ) (t : ℕ→ℝ) (s₀ : ℝ) (L : Tendsto t atTop (𝓝 s₀))
    (w : ℕ→I→SpaceModel→ℝ) (k : ℝ) (k₀ : 0<k) (r : ℕ)
    (param : ∀ n≥r,t n∈Icc δ (1:ℝ))
    (diff : ∀ n≥r,∀ i z,z∈K i→DifferentiableAt ℝ (w n i) (actualAxisRepack z).2)
    (floor : ∀ n≥r,∀ i z,z∈K i→k≤stationaryGraphPressure
      (c30rGSharpFromOriginal D Q (p i) (t n)) (c30rHeightSlope (w n i)) z)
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
  have band (a : ℝ) (A : a∈Icc δ (1:ℝ)) : a∈Icc (0:ℝ) 1 := ⟨δ₀.trans A.1,A.2⟩
  obtain ⟨n,hn,ε,ε₀,tn,u,u₀,B⟩ :=
    c30rTod5_one_late_original_height_is_one_fixed_temporal_clock_for_all_nearby_sharp_core_graphs
      D Q p K Kc src f1 t s₀ L w k k₀ r (fun n N=>band _ (param n N)) diff floor
  let J := Icc δ (1:ℝ)∩Ioo (s₀-ε) (s₀+ε)
  have near (a : ℝ) (A : a∈J) : |a-s₀|<ε := abs_lt.mpr
    ⟨by linarith only [A.2.1],by linarith only [A.2.2]⟩
  have tJ : t n∈J := by
    have h := abs_lt.mp tn
    exact ⟨param n hn,⟨by linarith only [h.1],by linarith only [h.2]⟩⟩
  have conn : IsPreconnected J := ((convex_Icc δ (1:ℝ)).inter (convex_Ioo (s₀-ε) (s₀+ε))).isPreconnected
  refine ⟨n,hn,ε,ε₀,tn,u,u₀,?_⟩
  intro J' i z Z
  obtain ⟨v,d,d₀,read,time⟩ :=
    c30rTod2_each_retained_original_stationary_room_has_its_true_future_affine_column_from_the_matched_clock_for_the_entire_closed_sharp_family
      D Q T TS TR TP (p i) z (src i z Z) (f1 i z Z)
  refine ⟨v,d,d₀,read,?_⟩
  intro c a A
  change a∈J at A
  let G := fun h=>c30rGSharpFromOriginal D Q (p i) h
  let σ := c30rTod5TrueComparisonClock (w n i) c
  have press (h : ℝ) (H : h∈J) : u≤graphActualClockSquare (G h) σ z := by
    simpa only [G,σ,zero_smul,add_zero] using B h (band h H.1) (near h H) i z Z c 0
  have raw (h : ℝ) (H : h∈J) : IsUnit (G h z).det ∧ (G h z).transpose=G h z ∧
      ∃ E : SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀ a b,chartB (G h) z a b=graphMinkowskiPair (E a) (E b) := by
    have ino := c30rTod5_the_closed_actual_parameter_interval_lives_inside_one_genuinely_open_original_metric_room_where_expected
      D Q (p i) z (src i z Z) h (band h H.1) (Or.inr (f1 i z Z))
    obtain ⟨d,S,E,read⟩ :=
      (c30rTod5_the_original_open_sharp_parameter_room_is_one_full_native_Lorentz_chart_family D Q (p i)).2.2 (h,z) ino
    exact ⟨isUnit_iff_ne_zero.mpr d.ne,S,E,fun a b=>
      (c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator (G h) z a b S).symm.trans (read a b)⟩
  have v' := c30rTod5_one_actual_retained_reference_clock_stays_future_across_its_whole_true_temporal_parameter_block
    G z σ J conn (fun _=>v) continuousOn_const raw
    (fun h H=>u₀.trans_le (press h H)) (fun h H=>time h (band h H.1))
    ⟨t n,tJ,seed n hn i z Z c _ d d₀ read⟩
  exact ⟨press a A,(v' a A).1⟩

#print axioms c30rTod2_the_same_late_actual_graph_pays_one_true_nearby_temporal_clock_and_its_original_future_sign_without_an_external_affine_column
end
end EMClassification.Tod4

