import TOD6_OTHER_END_ACTUAL_PROJECTED_ROOT_LIFTS_AND_COVERS_COMPONENT
import TOD6_OTHER_END_ACTUAL_PROJECTED_PRODUCT_CONTINUOUS_MARKED
import TOD6_OTHER_END_ACTUAL_PERSISTENT_SIDE_ROOT_TRUE_BOUNDARY
import TOD6_OTHER_END_ACTUAL_STRICT_VERTICAL_PAYS_CLOSED_SEGMENT_R2
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))
local notation "X" => OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)

/-- An exact projected epigraph in one original signed room supplies
the lifted root, its true boundary status and the area witness in the
original marked component, all at the same projected point. -/
theorem other_end_actual_same_projected_epigraph_root_and_interior_area_witness
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x₀ : H.outside) (q : X) (x : SpaceModel)
    (hX : q.point = E.ι x)
    (hq : q ∈ closure {l : X | ∃ p ∈ H.cutComponent x₀, p.val = l.point})
    (A W : Set M) (hA : IsOpen A) (hSub : A ⊆ H.outside)
    (hG : q.germ = 𝓝[A] q.point)
    (hP : ∀ p ∈ closure A ∩ W, A ∈ originalExteriorSideLabels H.outside p)
    (B : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel) (a : LabelPlane → ℝ)
    (U : Set LabelPlane) (hUo : IsOpen U) (hU : IsPreconnected U) (hU₀ : (0:LabelPlane) ∈ U)
    (ha0 : a 0 = 0) (haC : ContinuousOn a U)
    (ρ c : ℝ) (_hρ : 0 < ρ) (hc : c < ρ)
    (hAρ : ∀ y ∈ U, -ρ < a y ∧ a y < c)
    (hFar : ∀ y ∈ U, ∀ z ∈ Ioo (-ρ) ρ, E.R₀ < ‖x+B (y,z)‖)
    (hWin : ∀ y ∈ U, ∀ z ∈ Ioo (-ρ) ρ, E.ι (x+B (y,z)) ∈ W)
    (hSide : ∀ y ∈ U, ∀ z ∈ Ioo (-ρ) ρ, E.ι (x+B (y,z)) ∈ A ↔ a y < z) :
    ∃ L : LabelPlane → X, ContinuousOn L U ∧ L 0 = q ∧
      ∀ y ∈ U, (L y).point = E.ι (x+B (y,a y)) ∧ (L y).germ = 𝓝[A] (L y).point ∧
        (L y).point ∉ H.outside ∧
        L y ∈ closure {l : X | ∃ p ∈ H.cutComponent x₀, p.val = l.point} ∧
        ∃ p ∈ H.cutComponent x₀, p.val = E.ι (x+B (y,c)) := by
  let D := U ×ˢ Ioo (-ρ) ρ
  let F (u : LabelPlane × ℝ) := E.ι (x+B u)
  have hDF : ContinuousOn F D := H.other_end_actual_native_projected_product_continuous_on_marked_room
    E x B D (fun u hu => hFar u.1 hu.1 u.2 hu.2)
  have hK : originalWedgeEpigraph a U ρ ⊆ D := by
    rintro ⟨y,z⟩ hz
    exact ⟨hz.1,(hAρ y hz.1).1.trans hz.2.1,hz.2.2⟩
  have hMap : MapsTo F (originalWedgeEpigraph a U ρ) (H.outside ∩ range H.cut.inclusion) := by
    rintro ⟨y,z⟩ hz
    have hzI := (hK hz).2
    have hE := E.sameCut (hFar y hz.1 z hzI)
    exact ⟨hSub ((hSide y hz.1 z hzI).mpr hz.2.1),⟨E.cutChart (x+B (y,z)),hE.symm⟩⟩
  obtain ⟨N,hNo,hNE,hN⟩ := H.other_end_actual_same_projected_cut_product_has_ambient_open_representative
    E x B U (Ioo (-ρ) ρ) hUo isOpen_Ioo hFar
  have hBase : q.point = F (0,a 0) := by
    rw [ha0,hX]
    change E.ι x = E.ι (x+B (0,0))
    simp only [←Prod.zero_eq_mk,map_zero,add_zero]
  have hBaseW : q.point ∈ N := hBase.symm ▸ hN 0 hU₀ (a 0)
    ⟨(hAρ 0 hU₀).1,(hAρ 0 hU₀).2.trans hc⟩
  have hAnchor : ∀ p ∈ H.cutComponent x₀, p.val ∈ N ∩ A →
      p.val ∈ F '' originalWedgeEpigraph a U ρ := by
    intro p hp hp'
    have hPt : p.val ∈ range H.cut.inclusion ∩ N :=
      ⟨connectedComponentIn_subset H.cutInExterior x₀ hp,hp'.1⟩
    rw [hNE] at hPt
    obtain ⟨⟨y,z⟩,hY,hEq⟩ := hPt
    have hS : F (y,z) ∈ A := by
      change F (y,z) = p.val at hEq
      rw [hEq]
      exact hp'.2
    exact ⟨(y,z),⟨hY.1,(hSide y hY.1 z hY.2).mp hS,hY.2.2⟩,hEq⟩
  have hRoot : MapsTo (fun y => (y,a y)) U D :=
    fun y hy => ⟨hy,(hAρ y hy).1,(hAρ y hy).2.trans hc⟩
  have hVert (y : LabelPlane) (hy : y ∈ U) :
      MapsTo (fun t : ℝ => (y,t)) (Icc (a y) c) D :=
    fun t ht => ⟨hy,(hAρ y hy).1.trans_le ht.1,ht.2.trans_lt hc⟩
  have hVC (y : LabelPlane) (hy : y ∈ U) : ContinuousOn (fun t => F (y,t)) (Icc (a y) c) :=
    hDF.comp (continuous_const.prodMk continuous_id).continuousOn (hVert y hy)
  have hRoom (y : LabelPlane) (hy : y ∈ U) :
      MapsTo (fun t => F (y,t)) (Icc (a y) c) (closure A ∩ W) :=
    other_end_actual_strict_vertical_side_pays_closed_segment A W (fun t => F (y,t)) (a y) c
      (hAρ y hy).2 (hVC y hy)
      (fun t ht => hWin y hy t (hVert y hy ht).2)
      (fun t ht => (hSide y hy t (hVert y hy (Ioc_subset_Icc_self ht)).2).mpr ht.1)
  obtain ⟨L,hL,hL₀,hRead⟩ := H.other_end_actual_projected_root_lifts_and_covers_same_component
    x₀ q N (closure A ∩ W) A hNo hA hBaseW (by rw [hG]; exact self_mem_nhdsWithin)
    hq hP U hU a ρ c hc (fun y hy => (hAρ y hy).2) F (hDF.mono hK) hMap hAnchor
    0 hU₀ hBase (hG.trans (congrArg (fun p => 𝓝[A] p) hBase))
    (hDF.comp (continuousOn_id.prodMk haC) hRoot) hVC
    (fun y hy _ ht => ⟨(hRoom y hy ht).1,hRoom y hy ht⟩)
  refine ⟨L,hL,hL₀,?_⟩
  intro y hy
  obtain ⟨hY,hL',hC,hI⟩ := hRead y hy
  have hW' := hRoom y hy ⟨le_rfl,(hAρ y hy).2.le⟩
  have hNA : F (y,a y) ∉ A := fun h => lt_irrefl _ ((hSide y hy _ (hRoot hy).2).mp h)
  have hNB := other_end_actual_same_persistent_side_root_is_true_boundary H.outside A W
    (F (y,a y)) hP hW'.1 hW'.2 hNA
  exact ⟨hY,hL'.trans (congrArg (fun p => 𝓝[A] p) hY.symm),(by rw [hY]; exact hNB),hC,hI⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_same_projected_epigraph_root_and_interior_area_witness
