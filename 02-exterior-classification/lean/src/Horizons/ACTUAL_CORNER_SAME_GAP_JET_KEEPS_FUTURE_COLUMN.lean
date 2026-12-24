import TOD6_HORIZON_ACTUAL_CORNER_PHYSICAL_HESSIAN_SMOOTH_JET_RHS_R4
import TOD6_HORIZON_ACTUAL_BOTH_HEIGHTS_SAME_FUTURE_PHYSICAL_FRAME
import TOD6_HORIZON_ACTUAL_BOTH_ORIGINAL_HEIGHTS_PHYSICAL_TG_AT_GAP_R3
import TOD6_HORIZON_ACTUAL_CORNER_RAW_PHYSICAL_HESSIAN_PRICES_R5

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- The two original Lipschitz frontier heights in one real common
corner chart satisfy the actual relative Hessian bound on the
whole positive-gap region of a uniform smaller ball. -/
theorem ClassificationInput.actual_original_closed_horizons_jet_law_keeps_original_future_column
    (H : ClassificationInput (M:=M) (S:=S)) {p : M}
    (hPlus : p ∈ H.HplusClosed) (hMinus : p ∈ H.HminusClosed) :
    ∃ F : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel,
    FutureTimelike H.g H.timeDirection p (chartBackward p p (F (1,0))) ∧ ∃ R > (0:ℝ), ∃ d > (0:ℝ),
      ∃ K L C : NNReal, ∃ P Q : SpaceModel → ℝ,
      ∃ J : OriginalCornerFirstJet → OriginalCornerHessSlot, ContDiff ℝ ∞ J ∧
      LipschitzWith K P ∧ LipschitzWith L Q ∧ P 0 = 0 ∧ Q 0 = 0 ∧
      let B := Ioo (-d) d ×ˢ ball (0:SpaceModel) R
      MapsTo (fun y => extChartAt STModel p p+F y) B (extChartAt STModel p).target ∧
      (∀ y ∈ B,
        let Φ := (extChartAt STModel p).symm (extChartAt STModel p p+F y)
        (Φ ∈ H.outside ↔ Q y.2 < y.1 ∧ y.1 < P y.2) ∧
        (Φ ∈ H.HplusClosed ↔ y.1 = P y.2) ∧
        (Φ ∈ H.HminusClosed ↔ y.1 = Q y.2)) ∧
      (∀ x ∈ ball (0:SpaceModel) R, (P x,x) ∈ B ∧ (Q x,x) ∈ B ∧ ((Q x+P x)/2,x) ∈ B) ∧
      (∀ t u x, (t,x) ∈ B → (u,x) ∈ B → t < u →
        TimelikePiece H.g H.timeDirection
          ((extChartAt STModel p).symm (extChartAt STModel p p+F (t,x)))
          ((extChartAt STModel p).symm (extChartAt STModel p p+F (u,x)))) ∧
      (∀ x ∈ ball (0:SpaceModel) R, 0 < (P-Q) x →
        ContDiffAt ℝ ∞ P x ∧ ContDiffAt ℝ ∞ Q x ∧
        ‖fderiv ℝ (fderiv ℝ P) x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ Q) x‖ ≤ C ∧
        ‖fderiv ℝ (fderiv ℝ (P-Q)) x‖ ≤ (C:ℝ)*((P-Q) x+‖fderiv ℝ (P-Q) x‖) ∧
        (∀ b ∈ ({P,Q}:Set (SpaceModel → ℝ)), fderiv ℝ (fderiv ℝ b) x = J (x,b x,fderiv ℝ b x))) := by
  obtain ⟨A,hA,F,hAF,hFuture,R,hR,d,hd,K,L,P,Q,hP,hQ,hP₀,hQ₀,hChart,hBox,hVert,hRead,hDiff⟩ :=
    H.actual_original_closed_horizons_smooth_with_same_future_physical_frame hPlus hMinus
  let z := extChartAt STModel p p
  let U := ball (0:SpaceModel) R ×ˢ Ioo (-d) d
  let W := ball (0:SpaceModel) R ∩ {x | Q x < P x}
  have hU : IsOpen U := isOpen_ball.prod isOpen_Ioo
  have hW : IsOpen W := isOpen_ball.inter (isOpen_lt hQ.continuous hP.continuous)
  have hPD : ContDiffOn ℝ ∞ P W := fun x hx => (hDiff x hx).1.contDiffWithinAt
  have hQD : ContDiffOn ℝ ∞ Q W := fun x hx => (hDiff x hx).2.contDiffWithinAt
  have hTG (x : SpaceModel) (hx : x ∈ W) (b : SpaceModel → ℝ) (hb : b ∈ ({P,Q}:Set (SpaceModel → ℝ))) :
      ∀ u v : SpaceModel, ∃ w, fderiv ℝ (fun y => z+normWedgeGraph F b y) x w =
        immersionSecond (coordTensor H.g p) (fun y => z+normWedgeGraph F b y) x u v := by
    obtain ⟨hHi,hLo,hMid⟩ := hBox x hx.1
    have hN (f : SpaceModel → ℝ) :
        (fun y => z+normWedgeGraph F f y) = fun y => z+A (y,f y) := by
      funext y
      change z+F (f y,y) = z+A (y,f y)
      rw [hAF]
    rw [hN]
    have hBoth := H.actual_wedge_same_original_heights_totally_geodesic_at_gap p A hA z U hU W hW P Q x hx
      hPD hQD hx.2 hLo hHi hMid hChart (fun y hy => (hRead y hy).1) (fun y hy => (hRead y hy).2.1)
      (fun y hy => (hRead y hy).2.2) hVert
    rcases (show b = P ∨ b = Q from by simpa only [mem_insert_iff,mem_singleton_iff] using hb) with rfl|rfl
    · exact hBoth.1
    · exact hBoth.2
  obtain ⟨r,hr,C,hPress⟩ := H.actual_corner_true_common_physical_Hessian_prices p z
    ((extChartAt STModel p).map_source (mem_extChartAt_source p)) F P Q K L hP hQ hP₀ hQ₀ W hW
      (hPD.of_le (by simp)) (hQD.of_le (by simp)) hTG
  have hz : z ∈ (extChartAt STModel p).target :=
    (extChartAt STModel p).map_source (mem_extChartAt_source p)
  obtain ⟨jR,hjR,J,hJ,hJLaw⟩ := H.actual_corner_physical_Hessian_has_smooth_jet_rhs p z hz F
  have hPlot (b : SpaceModel → ℝ) (hb : Continuous b) (hb₀ : b 0 = 0) :
      ∀ᶠ x in 𝓝 (0:SpaceModel), z+normWedgeGraph F b x ∈ closedBall z jR := by
    have hc : Continuous (fun x => z+normWedgeGraph F b x) :=
      continuous_const.add (F.continuous.comp (hb.prodMk continuous_id))
    have hZ : z+normWedgeGraph F b 0 = z := by
      change z+F (b 0,0) = z
      rw [hb₀,←Prod.zero_eq_mk,map_zero,add_zero]
    have hn : closedBall z jR ∈ 𝓝 z :=
      mem_of_superset (ball_mem_nhds z hjR) ball_subset_closedBall
    exact hc.continuousAt.tendsto.eventually (hZ.symm ▸ hn)
  obtain ⟨j,hj,hNear⟩ := Metric.mem_nhds_iff.mp
    ((hPlot P hP.continuous hP₀).and (hPlot Q hQ.continuous hQ₀))
  let r₀ := min R (min r j)
  have hr₀ : 0 < r₀ := lt_min hR (lt_min hr hj)
  refine ⟨F,hFuture,r₀,hr₀,d,hd,K,L,C,P,Q,J,hJ,hP,hQ,hP₀,hQ₀,?_,?_,?_,?_,?_⟩
  · intro y hy
    have hY : (y.2,y.1) ∈ U := ⟨ball_subset_ball (min_le_left ..) hy.2,hy.1⟩
    simpa only [hAF] using hChart hY
  · intro y hy
    have hY : (y.2,y.1) ∈ U := ⟨ball_subset_ball (min_le_left ..) hy.2,hy.1⟩
    simpa only [hAF] using hRead (y.2,y.1) hY
  · intro x hx
    obtain ⟨hHi,hLo,hMid⟩ := hBox x (ball_subset_ball (min_le_left ..) hx)
    exact ⟨⟨hHi.2,hx⟩,⟨hLo.2,hx⟩,⟨hMid.2,hx⟩⟩
  · intro t u x ht hu hlt
    have htU : (x,t) ∈ U := ⟨ball_subset_ball (min_le_left ..) ht.2,ht.1⟩
    have huU : (x,u) ∈ U := ⟨ball_subset_ball (min_le_left ..) hu.2,hu.1⟩
    simpa only [hAF] using hVert t u x htU huU hlt
  · intro x hx hpq
    have hX : x ∈ W := ⟨ball_subset_ball (min_le_left ..) hx,sub_pos.mp hpq⟩
    obtain ⟨hC₀,hC₁⟩ := hPress x ⟨hX,ball_subset_ball ((min_le_right R (min r j)).trans (min_le_left r j)) hx⟩
    have hGrad : fderiv ℝ (P-Q) x = fderiv ℝ P x-fderiv ℝ Q x := by
      exact (((hDiff x hX).1.differentiableAt (by simp)).hasFDerivAt.sub
        ((hDiff x hX).2.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hPos : 0 < P x-Q x := hpq
    rw [abs_of_pos hPos,←hGrad] at hC₁
    have hnearX := hNear (ball_subset_ball ((min_le_right R (min r j)).trans (min_le_right r j)) hx)
    refine ⟨(hDiff x hX).1,(hDiff x hX).2,hC₀ P (by simp),hC₀ Q (by simp),hC₁,?_⟩
    intro b hb
    have hSet : b = P ∨ b = Q := by simpa only [mem_insert_iff,mem_singleton_iff] using hb
    have hReg : ContDiffOn ℝ (1+1) b W := by
      rcases hSet with rfl|rfl
      · exact hPD.of_le (by simp)
      · exact hQD.of_le (by simp)
    have hPlotB : z+normWedgeGraph F b x ∈ closedBall z jR := by
      rcases hSet with rfl|rfl
      · exact hnearX.1
      · exact hnearX.2
    have hChartB : z+normWedgeGraph F b x ∈ (extChartAt STModel p).target := by
      rcases hSet with rfl|rfl
      · change z+F (b x,x) ∈ _
        rw [←show A (x,b x) = F (b x,x) from hAF (x,b x)]
        exact hChart (hBox x hX.1).1
      · change z+F (b x,x) ∈ _
        rw [←show A (x,b x) = F (b x,x) from hAF (x,b x)]
        exact hChart (hBox x hX.1).2.1
    exact hJLaw b x hPlotB ((hReg x hX).contDiffAt (hW.mem_nhds hX))
      (H.actual_corner_hessian_of_true_translated_totally_geodesic_graph p z F b W hW hX hReg hChartB (hTG x hX b hb))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_original_closed_horizons_jet_law_keeps_original_future_column
