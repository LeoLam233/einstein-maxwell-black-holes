import C30RSeatSpin.OriginalPhysicalOneActualFiniteSpinDoubleOwnsItsUncutADMFrameAndAllItsMeasuredDiracGeometryR2

/-! On the already constructed physical Spin double every one of its
original regular crossing rooms is a smooth chart in both directions.
The local cut need not happen to be the chamber selected as a chart at
the seam center; its actual original two-way transition is sufficient.
No angular chart or signed spatial metric is reselected. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Tod4 SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

theorem every_actual_finite_crossing_room_and_its_own_inverse_are_smooth_in_the_same_measured_physical_double_even_when_the_atlas_uses_another_room
    {X Q I : Type*} [TopologicalSpace X] [TopologicalSpace Q]
    (U : Set X) (Uo : IsOpen U) [Nonempty U] (e : U≃ₜ Q)
    (C : ActualSpatialMetricAtlas Q) (A : ActualSpatialMetricAtlas X)
    (ρ : X≃ₜ X) (inv : ∀ x,ρ (ρ x)=x)
    (K : I→ActualSpinMetricDoubleRoom X) :
    let O := actualSpinNativeOriginalDoubleInteriorRoom U Uo e C
    (∀p : U,A.chart p.val=(O p).chart) →
    (∀p : U,A.chart (ρ p.val)=((O p).copy ρ).chart) →
    (∀x,x∉U→ρ x∉U→∃j,x∈(K j).chart.source ∧ A.chart x=(K j).chart) →
    (∀ i x,x∈(K i).chart.source→ρ x∈(K i).chart.source) →
    (∀ i x,x∈(K i).chart.source→(K i).compatibleAt ((K i).copy ρ) x) →
    (∀ i j x,x∈(K i).chart.source→x∈(K j).chart.source→
      ContDiffAt ℝ ∞ ((K j).chart ∘ (K i).chart.symm) ((K i).chart x)) →
    (∀ i p x,x∈(K i).chart.source→x∈(O p).chart.source→
      (O p).compatibleAt (K i) x ∧ (K i).compatibleAt (O p) x) →
    letI : ChartedSpace SpaceModel X := A.actualSamePhysicalChartedSpace
    IsManifold CutModel ∞ X →
    ∀i,ContMDiffOn CutModel CutModel ∞ (K i).chart (K i).chart.source ∧
      ContMDiffOn CutModel CutModel ∞ (K i).chart.symm (K i).chart.target := by
  intro O pos neg seam keep parity cross old
  letI : ChartedSpace SpaceModel X := A.actualSamePhysicalChartedSpace
  intro smooth
  letI : IsManifold CutModel ∞ X := smooth
  have changeAt (i:I) (x:X) (hx:x∈(K i).chart.source) :
      ContDiffAt ℝ ∞ ((K i).chart ∘ (A.chart x).symm) (A.chart x x) ∧
      ContDiffAt ℝ ∞ (A.chart x ∘ (K i).chart.symm) ((K i).chart x) := by
    by_cases h : x∈U
    · let p : U := ⟨x,h⟩
      have ep : A.chart x=(O p).chart := pos p
      have xp : x∈(O p).chart.source := ep ▸ A.memSource x
      obtain ⟨v,w⟩ := old i p x hx xp
      rw [ep]
      exact ⟨v.1,w.1⟩
    · by_cases hxR : ρ x∈U
      · let p : U := ⟨ρ x,hxR⟩
        have re : ρ p.val=x := inv x
        have ep : A.chart x=((O p).copy ρ).chart := re ▸ neg p
        have xa : x∈((O p).copy ρ).chart.source := ep ▸ A.memSource x
        have xr : ρ x∈(O p).chart.source := by
          rwa [ActualSpinMetricDoubleRoom.copy_source] at xa
        have ki : ρ x∈(K i).chart.source := keep i x hx
        have kr : x∈((K i).copy ρ).chart.source := by
          rw [ActualSpinMetricDoubleRoom.copy_source]
          exact ki
        obtain ⟨L,R⟩ := old i p (ρ x) ki xr
        have L' := ((O p).compatibleAt_copy (K i) ρ x).mpr L
        have R' := ((K i).compatibleAt_copy (O p) ρ x).mpr R
        have lift := ((K i).compatibleAt_uncopy ρ inv x).mpr (parity i (ρ x) ki)
        have fw := ActualSpinMetricDoubleRoom.compatibleAt_trans _ _ _ x xa kr L' lift
        have bw := ActualSpinMetricDoubleRoom.compatibleAt_trans _ _ _ x hx kr (parity i x hx) R'
        rw [ep]
        exact ⟨fw.1,bw.1⟩
      · obtain ⟨j,hj,ep⟩ := seam x h hxR
        rw [ep]
        exact ⟨cross j i x hj hx,cross i j x hx hj⟩
  have cf (x:X) : ContMDiffOn CutModel CutModel ∞ (A.chart x) (A.chart x).source :=
    contMDiffOn_chart (I:=CutModel) (x:=x)
  have cb (x:X) : ContMDiffOn CutModel CutModel ∞ (A.chart x).symm (A.chart x).target :=
    contMDiffOn_chart_symm (I:=CutModel) (x:=x)
  intro i
  constructor
  · intro x hx
    have a := (cf x).contMDiffAt ((A.chart x).open_source.mem_nhds (A.memSource x))
    have b : ContMDiffAt CutModel CutModel ∞ ((K i).chart ∘ (A.chart x).symm) (A.chart x x) :=
      contMDiffAt_iff_contDiffAt.mpr (changeAt i x hx).1
    have c := b.comp x a
    have same : (K i).chart=ᶠ[𝓝 x] (((K i).chart ∘ (A.chart x).symm) ∘ (A.chart x)) := by
      filter_upwards [(A.chart x).open_source.mem_nhds (A.memSource x)] with y hy
      change (K i).chart y=(K i).chart ((A.chart x).symm (A.chart x y))
      rw [(A.chart x).left_inv hy]
    exact (c.congr_of_eventuallyEq same).contMDiffWithinAt
  · intro y hy
    let x := (K i).chart.symm y
    have hx : x∈(K i).chart.source := (K i).chart.map_target hy
    have xy : (K i).chart x=y := (K i).chart.right_inv hy
    have a : ContMDiffAt CutModel CutModel ∞ (A.chart x ∘ (K i).chart.symm) y := by
      apply contMDiffAt_iff_contDiffAt.mpr
      exact xy ▸ (changeAt i x hx).2
    have b := (cb x).contMDiffAt ((A.chart x).open_target.mem_nhds ((A.chart x).map_source (A.memSource x)))
    have c := b.comp y a
    have d : ContinuousAt (K i).chart.symm y :=
      (K i).chart.symm.continuousOn.continuousAt ((K i).chart.open_target.mem_nhds hy)
    have same : (K i).chart.symm=ᶠ[𝓝 y] ((A.chart x).symm ∘ (A.chart x ∘ (K i).chart.symm)) := by
      filter_upwards [d.preimage_mem_nhds ((A.chart x).open_source.mem_nhds (A.memSource x))] with z hz
      change (K i).chart.symm z=(A.chart x).symm (A.chart x ((K i).chart.symm z))
      rw [(A.chart x).left_inv hz]
    exact (c.congr_of_eventuallyEq same).contMDiffWithinAt

#print axioms every_actual_finite_crossing_room_and_its_own_inverse_are_smooth_in_the_same_measured_physical_double_even_when_the_atlas_uses_another_room
end
end EMClassification.Tod3.SpinEnd
