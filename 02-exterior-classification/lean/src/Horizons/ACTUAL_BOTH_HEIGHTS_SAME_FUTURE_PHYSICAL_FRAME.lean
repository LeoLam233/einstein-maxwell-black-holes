import TOD6_HORIZON_ACTUAL_ORIGINAL_CORNER_SAME_TIMELIKE_BOX_R5
import TOD6_HORIZON_ACTUAL_WEDGE_SAME_UPPER_HEIGHT_ON_TRUE_GAP
import TOD6_HORIZON_ACTUAL_WEDGE_SAME_LOWER_HEIGHT_ON_TRUE_GAP
import TOD6_HORIZON_ACTUAL_WEDGE_COMMON_BASE_CONTAINS_HEIGHTS_R3

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

theorem ClassificationInput.actual_original_closed_horizons_smooth_with_same_future_physical_frame
    (H : ClassificationInput (M:=M) (S:=S)) {p : M}
    (hPlus : p ∈ H.HplusClosed) (hMinus : p ∈ H.HminusClosed) :
    ∃ A : (SpaceModel × ℝ) →L[ℝ] SpaceTimeModel, Injective A ∧
    ∃ F : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel,
    (∀ y : SpaceModel × ℝ, A y = F (y.2,y.1)) ∧
    FutureTimelike H.g H.timeDirection p (chartBackward p p (F (1,0))) ∧
    ∃ r > 0, ∃ d > 0, ∃ kPlus kMinus : NNReal, ∃ bPlus bMinus : SpaceModel → ℝ,
      LipschitzWith kPlus bPlus ∧ LipschitzWith kMinus bMinus ∧ bPlus 0 = 0 ∧ bMinus 0 = 0 ∧
      MapsTo (fun y => extChartAt STModel p p+A y) (ball (0:SpaceModel) r ×ˢ Ioo (-d) d) (extChartAt STModel p).target ∧
      (∀ x ∈ ball (0:SpaceModel) r, (x,bPlus x) ∈ ball (0:SpaceModel) r ×ˢ Ioo (-d) d ∧
        (x,bMinus x) ∈ ball (0:SpaceModel) r ×ˢ Ioo (-d) d ∧
        (x,(bMinus x+bPlus x)/2) ∈ ball (0:SpaceModel) r ×ˢ Ioo (-d) d) ∧
      (∀ t u x, (x,t) ∈ ball (0:SpaceModel) r ×ˢ Ioo (-d) d →
        (x,u) ∈ ball (0:SpaceModel) r ×ˢ Ioo (-d) d → t < u →
        TimelikePiece H.g H.timeDirection
          ((extChartAt STModel p).symm (extChartAt STModel p p+A (x,t)))
          ((extChartAt STModel p).symm (extChartAt STModel p p+A (x,u)))) ∧
      (∀ y ∈ ball (0:SpaceModel) r ×ˢ Ioo (-d) d,
        let Φ := (extChartAt STModel p).symm (extChartAt STModel p p+A y)
        (Φ ∈ H.outside ↔ bMinus y.1 < y.2 ∧ y.2 < bPlus y.1) ∧
        (Φ ∈ H.HplusClosed ↔ y.2 = bPlus y.1) ∧
        (Φ ∈ H.HminusClosed ↔ y.2 = bMinus y.1)) ∧
      (∀ x ∈ ball (0:SpaceModel) r ∩ {x | bMinus x < bPlus x},
        ContDiffAt ℝ ∞ bPlus x ∧ ContDiffAt ℝ ∞ bMinus x) := by
  obtain ⟨L,η,hη,r,hr,d,hd,kPlus,kMinus,bPlus,bMinus,_,hChart,_,hVert,hTime,
    hbPlus,hbMinus,hbPlus0,hbMinus0,hRead⟩ :=
    H.original_closed_horizons_same_timelike_box hPlus hMinus
  let e := extChartAt STModel p
  let z := e p
  let J := fluxBoxFrame η hη
  let C : (SpaceModel × ℝ) →L[ℝ] (ℝ × SpaceModel) :=
    (ContinuousLinearMap.snd ℝ SpaceModel ℝ).prod (ContinuousLinearMap.fst ℝ SpaceModel ℝ)
  let A := L.symm.toContinuousLinearMap.comp (J.toContinuousLinearMap.comp C)
  let U := ball (0:SpaceModel) r ×ˢ Ioo (-d) d
  have hU : IsOpen U := isOpen_ball.prod isOpen_Ioo
  have hU0 : (0:SpaceModel × ℝ) ∈ U := ⟨mem_ball_self hr,neg_lt_zero.mpr hd,hd⟩
  have hC : MapsTo (fun y => z + A y) U e.target :=
    fun y hy => hChart (show (y.2,y.1) ∈ Ioo (-d) d ×ˢ ball (0:SpaceModel) r from ⟨hy.2,hy.1⟩)
  have hR (y : SpaceModel × ℝ) (hy : y ∈ U) :
      let w := e.symm (z+A y)
      (w ∈ H.outside ↔ bMinus y.1 < y.2 ∧ y.2 < bPlus y.1) ∧
      (w ∈ H.HplusClosed ↔ y.2 = bPlus y.1) ∧
      (w ∈ H.HminusClosed ↔ y.2 = bMinus y.1) := hRead (y.2,y.1) ⟨hy.2,hy.1⟩
  have hAxis : (nullFluxBoxLinear L η hη) (eAxis 0) = A (0,1) := by
    have he : fluxBoxFrame 1 (by norm_num) (1,0) = eAxis 0 := by
      rw [fluxBoxFrame_vertical]
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [chronologyFixedTimeVector,eAxis]
      · simp [chronologyFixedTimeVector,eAxis,Fin.succ_ne_zero]
    rw [←he]
    exact nullFluxBoxLinear_apply_frame L η hη (1,0)
  have hT (y : SpaceModel × ℝ) (hy : y ∈ U) :
      chartB (coordTensor H.g p) (z+A y) (A (0,1)) (A (0,1)) < 0 := by
    let x := e.symm (z+A y)
    have hxS : x ∈ e.source := e.map_target (hC hy)
    have hxE : e x = z+A y := e.right_inv (hC hy)
    rw [←hxE,chartB_read_at_source H.g p x hxS,←hAxis]
    exact (hTime (y.2,y.1) ⟨hy.2,hy.1⟩).1
  have hVt (t u : ℝ) (x : SpaceModel) (ht : (x,t) ∈ U) (hu : (x,u) ∈ U) (hLt : t < u) :
      TimelikePiece H.g H.timeDirection (e.symm (z+A (x,t))) (e.symm (z+A (x,u))) :=
    hVert t u x ⟨ht.2,ht.1⟩ ⟨hu.2,hu.1⟩ hLt
  obtain ⟨r₀,hr₀,hHeights⟩ := horizon_wedge_common_base_keeps_both_heights_and_midpoint U hU hU0
    bPlus bMinus hbPlus.continuous.continuousAt hbMinus.continuous.continuousAt hbPlus0 hbMinus0
  have hAI : Injective A := by
    intro y y' hY
    have hh := J.injective (L.symm.injective hY)
    exact Prod.ext (congrArg Prod.snd hh) (congrArg Prod.fst hh)
  let F := J.trans L.symm
  have hAF (y : SpaceModel × ℝ) : A y = F (y.2,y.1) := rfl
  have hTF : FutureTimelike H.g H.timeDirection p (chartBackward p p (F (1,0))) := by
    have h0 : (0:ℝ × SpaceModel) ∈ Ioo (-d) d ×ˢ ball (0:SpaceModel) r :=
      ⟨⟨neg_lt_zero.mpr hd,hd⟩,mem_ball_self hr⟩
    let q := e.symm (z+L.symm (J (0:ℝ × SpaceModel)))
    have h₀ := hTime (0:ℝ × SpaceModel) h0
    change FutureTimelike H.g H.timeDirection q (chartBackward p q ((nullFluxBoxLinear L η hη) (eAxis 0))) at h₀
    have hqp : q = p := by
      change e.symm (z+L.symm (J (0:ℝ × SpaceModel))) = p
      rw [map_zero,map_zero,add_zero,e.left_inv (mem_extChartAt_source p)]
    rw [hqp,hAxis,hAF] at h₀
    exact h₀
  refine ⟨A,hAI,F,hAF,hTF,min r r₀,lt_min hr hr₀,d,hd,kPlus,kMinus,bPlus,bMinus,
    hbPlus,hbMinus,hbPlus0,hbMinus0,?_,?_,?_,?_,?_⟩
  · intro y hy
    exact hC ⟨ball_subset_ball (min_le_left ..) hy.1,hy.2⟩
  · intro x hx
    obtain ⟨hHi,hLo,hMid⟩ := hHeights x (ball_subset_ball (min_le_right ..) hx)
    exact ⟨⟨hx,hHi.2⟩,⟨hx,hLo.2⟩,⟨hx,hMid.2⟩⟩
  · intro t u x ht hu htu
    exact hVt t u x ⟨ball_subset_ball (min_le_left ..) ht.1,ht.2⟩
      ⟨ball_subset_ball (min_le_left ..) hu.1,hu.2⟩ htu
  · intro y hy
    exact hR y ⟨ball_subset_ball (min_le_left ..) hy.1,hy.2⟩
  · intro x hx
    obtain ⟨hHi,hLo,hMid⟩ := hHeights x (ball_subset_ball (min_le_right ..) hx.1)
    refine ⟨?_,?_⟩
    · exact H.actual_wedge_same_upper_height_smooth_in_positive_gap p A z U hU
        bPlus bMinus x hx.2 hLo hHi hMid hC (fun y hy => (hR y hy).1)
        (fun y hy => (hR y hy).2.1) hT hVt
    · exact H.actual_wedge_same_lower_height_smooth_in_positive_gap p A z U hU
        bPlus bMinus x hx.2 hLo hHi hMid hC (fun y hy => (hR y hy).1)
        (fun y hy => (hR y hy).2.2) hT hVt

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_original_closed_horizons_smooth_with_same_future_physical_frame