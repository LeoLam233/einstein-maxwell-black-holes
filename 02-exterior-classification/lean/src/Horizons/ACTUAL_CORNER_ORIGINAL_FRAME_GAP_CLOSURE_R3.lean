import TOD6_HORIZON_ACTUAL_CORNER_GAP_ACCUMULATION_R2
import TOD6_HORIZON_ACTUAL_BOTH_HEIGHTS_EXACT_ORIGINAL_PHYSICAL_FRAME_R2

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

omit [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M] in
/-- An arbitrary genuine affine readout on the same ambient chart
sends its admissible open box to the original manifold as an open set. -/
theorem horizon_actual_open_image_of_affine_physical_chart
    (p : M) (z : SpaceTimeModel) (F : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel)
    (U : Set (ℝ × SpaceModel)) (hU : IsOpen U)
    (hIn : MapsTo (fun b => z+F b) U (extChartAt STModel p).target) :
    IsOpen ((fun b => (extChartAt STModel p).symm (z+F b)) '' U) := by
  let e := extChartAt STModel p
  let f := fun b : ℝ × SpaceModel => z+F b
  have hFopen : IsOpenMap f := (Homeomorph.addLeft z).isOpenMap.comp F.isOpenMap
  have hTar : f '' U ⊆ e.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact hIn hx
  have he : e.symm '' (f '' U) = e.source ∩ e ⁻¹' (f '' U) := by
    ext q
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨e.map_target (hTar hx),by change e (e.symm x) ∈ f '' U; rw [e.right_inv (hTar hx)]; exact hx⟩
    · rintro ⟨hq,hFq⟩
      exact ⟨e q,hFq,e.left_inv hq⟩
  have hOpen : IsOpen (e.source ∩ e ⁻¹' (f '' U)) :=
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) (hFopen _ hU)
  rw [←he,image_image] at hOpen
  exact hOpen

/-- Positive original-gap points accumulate at the chosen original
corner in every smaller spatial radius, because the ambient point
is in the closure of the same actual exterior. -/
theorem ClassificationInput.actual_corner_positive_gap_local_closure
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (hcl : p ∈ closure H.outside)
    (F : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel)
    (B : Set (ℝ × SpaceModel)) (hB : IsOpen B) (h₀ : (0:ℝ × SpaceModel) ∈ B)
    (hb : MapsTo (fun t => extChartAt STModel p p+F t) B (extChartAt STModel p).target)
    (P Q : SpaceModel → ℝ)
    (hRead : ∀ y ∈ B, (extChartAt STModel p).symm (extChartAt STModel p p+F y) ∈ H.outside ↔
      Q y.2 < y.1 ∧ y.1 < P y.2) (r : ℝ) (hr : 0 < r) :
    (0:SpaceModel) ∈ closure (ball 0 r ∩ {x | 0 < (P-Q) x}) := by
  let z := extChartAt STModel p p
  let Φ := fun t : ℝ × SpaceModel => (extChartAt STModel p).symm (z+F t)
  have hΦ0 : Φ 0 = p := by
    change (extChartAt STModel p).symm (z+F 0) = p
    rw [map_zero,add_zero]
    exact (extChartAt STModel p).left_inv (mem_extChartAt_source p)
  have hCl : (0:SpaceModel) ∈ closure {x | 0 < P x-Q x} :=
    horizon_actual_corner_gap_accumulates_at_origin Φ H.outside P Q B hB h₀
      (fun U hU hUo => horizon_actual_open_image_of_affine_physical_chart p z F U hUo (hb.mono hU Subset.rfl))
      hRead (hΦ0.symm ▸ hcl)
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨x,hx,hP⟩ := mem_closure_iff_nhds.mp hCl _
    (inter_mem hU (ball_mem_nhds (0:SpaceModel) hr))
  exact ⟨x,hx.1,hx.2,hP⟩

end
end EMClassification
#print axioms EMClassification.horizon_actual_open_image_of_affine_physical_chart
#print axioms EMClassification.ClassificationInput.actual_corner_positive_gap_local_closure
