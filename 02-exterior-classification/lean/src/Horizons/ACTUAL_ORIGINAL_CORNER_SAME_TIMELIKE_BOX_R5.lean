import TOD6_HORIZON_ACTUAL_FIXED_CONE_BOTH_BOUNDARY_GRAPHS_R4
import TOD6_ACTUAL_VISIBLE_HORIZON_ORIENTED_BOUNDED_GRAPH

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The original past and future horizons in one actual spacetime
timelike cone box at a point of their closed intersection. -/
theorem ClassificationInput.original_closed_horizons_same_timelike_box
    (H : ClassificationInput (M:=M) (S:=S)) {p : M}
    (hPlus : p ∈ H.HplusClosed) (hMinus : p ∈ H.HminusClosed) :
    let z := extChartAt STModel p p
    ∃ L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel, ∃ η : ℝ, ∃ hη : η^2 = 1,
    ∃ r > 0, ∃ d > 0, ∃ KPlus KMinus : NNReal, ∃ bPlus bMinus : SpaceModel → ℝ,
      let J := fluxBoxFrame η hη
      let Φ := chronologyActualFramePoint p L z ∘ J
      let B := Ioo (-d) d ×ˢ ball (0 : SpaceModel) r
      Φ 0 = p ∧
      MapsTo (fun y => z + L.symm (J y)) B (extChartAt STModel p).target ∧
      InjOn Φ B ∧
      (∀ t u x, (t,x) ∈ B → (u,x) ∈ B → t < u →
        TimelikePiece H.g H.timeDirection (Φ (t,x)) (Φ (u,x))) ∧
      (∀ y ∈ B, FutureTimelike H.g H.timeDirection (Φ y)
        (chartBackward p (Φ y) ((nullFluxBoxLinear L η hη) (eAxis 0)))) ∧
      LipschitzWith KPlus bPlus ∧ LipschitzWith KMinus bMinus ∧ bPlus 0 = 0 ∧ bMinus 0 = 0 ∧
      ∀ y ∈ B, (Φ y ∈ H.outside ↔ bMinus y.2 < y.1 ∧ y.1 < bPlus y.2) ∧
        (Φ y ∈ H.HplusClosed ↔ y.1 = bPlus y.2) ∧
        (Φ y ∈ H.HminusClosed ↔ y.1 = bMinus y.2) := by
  dsimp only
  let z := extChartAt STModel p p
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  let F := chronoFuture H.g H.timeDirection H.saturatedEnd
  have hP : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨q,hq,hyq⟩
    exact Filter.mem_of_superset ((chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz
      H.timeDirection H.direction_continuous H.timelike_direction q).mem_nhds hyq)
      (fun x hx => ⟨q,hq,hx⟩)
  have hF : IsOpen F := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨q,hq,hqy⟩
    exact Filter.mem_of_superset ((chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz
      H.timeDirection H.direction_continuous H.timelike_direction q).mem_nhds hqy)
      (fun x hx => ⟨q,hq,hx⟩)
  obtain ⟨L,η,hη,δ,hδ,hMap,hVert,h0,hcont,hInj,hopen,hcone⟩ :=
    nullFlux_actual_box_with_chart H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction p
  let J := fluxBoxFrame η hη
  let Φ := chronologyActualFramePoint p L z ∘ J
  have hpast {x y} : y ∈ P → TimelikePiece H.g H.timeDirection x y → x ∈ P := by
    rintro ⟨q,hq,hyq⟩ hxy
    exact ⟨q,hq,(Relation.TransGen.single hxy).trans hyq⟩
  have hfuture {x y} : x ∈ F → TimelikePiece H.g H.timeDirection x y → y ∈ F := by
    rintro ⟨q,hq,hqx⟩ hxy
    exact ⟨q,hq,hqx.trans (Relation.TransGen.single hxy)⟩
  have hP0 : Φ 0 ∈ frontier P := by rw [show Φ 0 = p from h0]; exact hPlus
  have hF0 : Φ 0 ∈ frontier F := by rw [show Φ 0 = p from h0]; exact hMinus
  obtain ⟨r,hr,d,hd,KPlus,KMinus,bPlus,bMinus,hbPlus,hbMinus,hbPlus0,hbMinus0,hread⟩ :=
    horizon_fixed_cone_read_both_boundaries Φ (TimelikePiece H.g H.timeDirection)
      δ hδ hP hF hP0 hF0 hcont hopen hcone hpast hfuture
  let B := Ioo (-(min d (δ/2))) (min d (δ/2)) ×ˢ ball (0:SpaceModel) (min r (δ/2))
  have hB : B ⊆ ball (0:ℝ × SpaceModel) δ := by
    intro y hy
    change dist y 0 < δ
    rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_lt_iff]
    exact ⟨((abs_lt.mpr hy.1).trans_le (min_le_right ..)).trans (half_lt_self hδ),
      ((mem_ball_zero_iff.mp hy.2).trans_le (min_le_right ..)).trans (half_lt_self hδ)⟩
  refine ⟨L,η,hη,min r (δ/2),lt_min hr (half_pos hδ),min d (δ/2),lt_min hd (half_pos hδ),
    KPlus,KMinus,bPlus,bMinus,h0,hMap.mono_left hB,hInj.mono hB,?_,?_,hbPlus,hbMinus,hbPlus0,hbMinus0,?_⟩
  · intro t u x ht hu htu
    apply hcone (t,x) (hB ht) (u,x) (hB hu) htu
    simpa only [sub_self,norm_zero] using mul_pos hδ (sub_pos.mpr htu)
  · intro y hy
    have hf := hVert y (hB hy)
    have hJ := nullArea_actual_box_vertical_read H.g H.timeDirection p L z η hη y
      (hMap (hB hy)) hf.1 hf.2
    exact hJ
  · intro y hy
    exact hread y ⟨abs_lt.mp ((abs_lt.mpr hy.1).trans_le (min_le_left ..)),
      ball_subset_ball (min_le_left ..) hy.2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_closed_horizons_same_timelike_box
