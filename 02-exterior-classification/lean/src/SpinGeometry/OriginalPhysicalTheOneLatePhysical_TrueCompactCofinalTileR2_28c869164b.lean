import C30RSeatSpin.OriginalPhysicalOneTrueCompactComparisonAtlasPaysItsUniformWeightedAngleForEveryActualLaterGraphR2
import C30RSeatSpin.OriginalPhysicalTheTrueOpenSharpCoreTileContainsEveryTimeTranslateOfTheSamePhysicalOrbitEvenAtZeroParameter

/-! The selected comparison clock is known temporal on the genuine
compact price tiles. It supplies its own open pressure neighborhood
and uniform weighted derivative reserve on those tiles in the
original exterior, before transport to any later filling. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

variable {M S I : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [Fintype I]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

private theorem c30rTod2_original_fixed_height_clock_is_smooth_and_its_pressure_is_continuous_on_each_true_open_product_room
    (G : ℝ→Cov2) (w : SpaceModel→ℝ) (c : ℝ)
    (V : Set SpaceModel) (Vo : IsOpen V) (ws : ContDiffOn ℝ ∞ w V)
    (O : Set (ℝ×SpaceTimeModel))
    (mapV : ∀ x∈O,(actualAxisRepack x.2).2∈V)
    (gS : ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j) O)
    (det : ∀ z∈O,IsUnit (G z.1 z.2).det) :
    let θ := c30rTod5TrueComparisonClock w c
    ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>θ z.2) O ∧
      ContinuousOn (fun z : ℝ×SpaceTimeModel=>graphActualClockSquare (G z.1) θ z.2) O := by
  intro θ
  let x : (ℝ×SpaceTimeModel)→SpaceModel := fun z=>(actualAxisRepack z.2).2
  have xc : ContDiff ℝ ∞ x :=
    ((ContinuousLinearMap.snd ℝ ℝ SpaceModel).contDiff.comp actualAxisRepack.contDiff).comp contDiff_snd
  have θs : ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>θ z.2) O := by
    change ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>axisRead 0 z.2-w (x z)+c) O
    exact (((axisRead 0).contDiff.comp contDiff_snd).contDiffOn.sub (ws.comp xc.contDiffOn mapV)).add contDiffOn_const
  have ds : ContDiffOn ℝ ∞ (fun z=>fderiv ℝ w (x z)) O :=
    (ws.fderiv_of_isOpen Vo (m:=∞) (by simp)).comp xc.contDiffOn mapV
  let cov (i : Ix4) (z : ℝ×SpaceTimeModel) := graphActualClockCovector θ z.2 i
  let A : (ℝ×SpaceTimeModel)→Matrix Ix4 Ix4 ℝ := fun z=>G z.1 z.2
  have iv (i j : Ix4) : ContinuousOn (fun z=>(A z)⁻¹ i j) O :=
    (actualMatrix_inverse_coefficient_contDiffOn O A gS (fun z Z=>(det z Z).ne_zero) i j).continuousOn
  have cc (i : Ix4) : ContinuousOn (cov i) O := by
    have read (z : ℝ×SpaceTimeModel) (Z : z∈O) :
        graphActualClockCovector θ z.2=actualFillingTimeGraphConormal
          (fun i=>fderiv ℝ w (x z) (endUnitAxis i)) :=
      c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height w c z.2
        ((ws.contDiffAt (Vo.mem_nhds (mapV z Z))).differentiableAt (by simp))
    cases i using Fin.cases with
    | zero =>
      refine (continuousOn_const (c:=(1:ℝ))).congr ?_
      intro z Z
      change graphActualClockCovector θ z.2 0=1
      rw [read z Z]
      rfl
    | succ i =>
      have cs : ContinuousOn (fun z=>(fderiv ℝ w (x z)) (endUnitAxis i)) O :=
        (ds.clm_apply contDiffOn_const).continuousOn
      refine cs.neg.congr ?_
      intro z Z
      change graphActualClockCovector θ z.2 i.succ=-(fderiv ℝ w (x z) (endUnitAxis i))
      rw [read z Z]
      rfl
  refine ⟨θs,?_⟩
  change ContinuousOn (fun z=> -dotProduct (fun i=>cov i z) ((A z)⁻¹ *ᵥ (fun i=>cov i z))) O
  simp only [Matrix.mulVec,dotProduct]
  exact (continuousOn_finset_sum _ (fun i _=>(cc i).mul
    (continuousOn_finset_sum _ (fun j _=>(iv i j).mul (cc j))))).neg

/-- The common price constants are derived from actual compact
parameter/height tiles of the original exterior and one genuinely
temporal comparison height. No stand-alone open temporal room or
bound for the inverse metric or clock derivatives is assumed. -/
theorem c30rTod2_one_same_late_physical_clock_and_its_compact_original_tiles_pay_the_complete_common_weighted_reserve_before_any_filling_transport
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : I→C30RBase H) (w : I→SpaceModel→ℝ) (c : ℝ)
    (V : I→Set SpaceModel) (Vo : ∀ i,IsOpen (V i))
    (W : ∀ i,ContDiffOn ℝ ∞ (w i) (V i))
    (K : I→Set (ℝ×SpaceTimeModel)) (Kc : ∀ i,IsCompact (K i))
    (src : ∀ i z,z∈K i→c30rInsideSource H (p i) z.2)
    (band : ∀ i z,z∈K i→z.1∈Icc (0:ℝ) 1)
    (f : ∀ i z,z∈K i→c30rOriginalF H (c30rSourceRoom D (p i) z.2)<1)
    (v : ∀ i z,z∈K i→(actualAxisRepack z.2).2∈V i)
    (temp : ∀ i z,z∈K i→0<graphActualClockSquare (c30rGSharpFromOriginal D Q (p i) z.1)
      (c30rTod5TrueComparisonClock (w i) c) z.2) :
    ∃ a b C L : ℝ,0≤a ∧ 0≤b ∧ 0≤C ∧ 0<L ∧
      ∀ i z,z∈K i→C30RLead14OriginalWeightedReserve (c30rGSharpFromOriginal D Q (p i) z.1)
        (c30rTod5TrueComparisonClock (w i) c) z.2 a b C L := by
  let G (i : I) := c30rGSharpFromOriginal D Q (p i)
  let θ (i : I) := c30rTod5TrueComparisonClock (w i) c
  let π := fun z : ℝ×SpaceTimeModel=>(actualAxisRepack z.2).2
  have πC : Continuous π := continuous_snd.comp (actualAxisRepack.continuous.comp continuous_snd)
  let O (i : I) := c30rTod5ActualOpenRawSharpRoom D Q (p i) ∩ π ⁻¹' V i
  have raw (i : I) := c30rTod5_the_original_open_sharp_parameter_room_is_one_full_native_Lorentz_chart_family D Q (p i)
  have Oo (i : I) : IsOpen (O i) := (raw i).1.inter ((Vo i).preimage πC)
  have gs (i : I) (a b : Ix4) :
      ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G i z.1 z.2 a b) (O i) :=
    ((raw i).2.1 a b).mono inter_subset_left
  have det (i : I) (z : ℝ×SpaceTimeModel) (Z : z∈O i) : IsUnit (G i z.1 z.2).det :=
    isUnit_iff_ne_zero.mpr (((raw i).2.2 z Z.1).1.ne)
  have Ksub (i : I) : K i⊆O i := by
    intro z Z
    exact ⟨c30rTod5_the_closed_actual_parameter_interval_lives_inside_one_genuinely_open_original_metric_room_where_expected
      D Q (p i) z.2 (src i z Z) z.1 (band i z Z) (Or.inr (f i z Z)),v i z Z⟩
  have Wq (i : I) := c30rTod2_original_fixed_height_clock_is_smooth_and_its_pressure_is_continuous_on_each_true_open_product_room
    (G i) (w i) c (V i) (Vo i) (W i) (O i) (fun z Z=>Z.2) (gs i) (det i)
  let P (i : I) := fun z : ℝ×SpaceTimeModel=>graphActualClockSquare (G i z.1) (θ i) z.2
  let U (i : I) := O i∩(P i) ⁻¹' Ioi 0
  have Uo (i : I) : IsOpen (U i) := (Wq i).2.isOpen_inter_preimage (Oo i) isOpen_Ioi
  exact c30rTod5_finitely_many_true_sharp_rooms_have_one_original_fixed_comparison_reserve
    G θ U K Uo Kc (fun i z Z=>⟨Ksub i Z,temp i z Z⟩)
    (fun i a b=>(gs i a b).mono inter_subset_left) (fun i z Z=>det i z Z.1)
    (fun i=>(Wq i).1.mono inter_subset_left) (fun i z Z=>Z.2)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_one_same_late_physical_clock_and_its_compact_original_tiles_pay_the_complete_common_weighted_reserve_before_any_filling_transport
