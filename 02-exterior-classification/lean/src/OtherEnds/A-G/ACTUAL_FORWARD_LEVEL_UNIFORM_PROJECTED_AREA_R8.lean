import TOD6_OTHER_END_ACTUAL_FORWARD_LEVEL_RADIAL_TARGET
import TOD6_OTHER_END_ACTUAL_GLOBAL_PROJECTED_LEVEL_BUDGET_R5
import TOD6_OTHER_END_ACTUAL_RADIAL_TARGET_SPHERE_LABELS_BOREL_R2
import TOD6_OTHER_END_ACTUAL_POINTWISE_PRICE_FIXED_MOVING_HIT_CHART_R5
import TOD6_OTHER_END_ACTUAL_GLOBAL_HIT_MAP_LOCAL_AREA_CHART_R3
open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace EMClassification
noncomputable section
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)}
attribute [local instance] actualPathCoverTopology

/-- C30R §4: the original forward-arrival level of any other marked
asymptotically flat end has uniformly finite orthogonal projection area.
The bound is the genuine area of the original selected source sphere. -/
theorem other_end_actual_forward_arrival_level_uniform_projected_area
    (A : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (proj : SpaceModel →L[ℝ] LabelPlane) (hProj : ∀ v, ‖proj v‖ ≤ ‖v‖)
    (x₀ : H.outside) (origin : SpaceModel) (hOrigin : H.R < ‖origin‖)
    {R : ℝ} (hR : H.R < R) (hs : H.GoodSphere R) (a₀ : ActualEndUnitSphere) :
    ∃ (C : ENNReal) (r₀ : ℝ), C < (⊤ : ENNReal) ∧ A.R₀ < r₀ ∧
      ∀ r > r₀, ∀ t : ℝ,
        volume (proj '' {x : SpaceModel | r ≤ ‖x‖ ∧ ∃ p : H.outside, A.ι x = p.val ∧
            p.val ∈ H.rayRegion R ∧ H.otherEndActualForwardArrival (range (H.actualSphereChart hR)) p = t})
          ≤ C := by
  obtain ⟨ν,hνfin,hν⟩ := H.actualSphereArea_exists hs a₀
  let _ : IsFiniteMeasure ν := hνfin
  obtain ⟨rc,hrc,hChart⟩ :=
    ActualSphereRay.other_end_actual_original_far_end_hit_in_cartesian_coordinates_uniform A
  obtain ⟨rm,hrm,hMeasure⟩ := other_end_actual_radial_target_sphere_labels_are_Borel A
  obtain ⟨rp,hrp,hPrices⟩ := other_end_actual_pointwise_price_in_a_fixed_moving_hit_chart
    (x₀:=x₀) A proj hProj
  let r₀ := max rc (max rm rp) + 1
  have hc₀ : rc < r₀ := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have hm₀ : rm < r₀ := lt_add_of_le_of_pos
    ((le_max_left rm rp).trans (le_max_right rc (max rm rp))) zero_lt_one
  have hp₀ : rp < r₀ := lt_add_of_le_of_pos
    ((le_max_right rm rp).trans (le_max_right rc (max rm rp))) zero_lt_one
  have hA₀ : A.R₀ < r₀ := ((le_max_left _ _).trans hrc).trans_lt hc₀
  refine ⟨ENNReal.ofReal 2 * ν univ,r₀,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _),hA₀,?_⟩
  intro r hr t
  let T := A.ι '' {x : SpaceModel | r ≤ ‖x‖}
  have hOriginal := H.other_end_actual_forward_level_supplies_its_original_radial_target x₀
    origin hOrigin hR hs a₀ A r (hA₀.trans hr) t
  apply other_end_actual_projected_level_global_sphere_budget (H:=H) (x₀:=x₀)
    (hR:=hR) (time:=t) A hs proj T hOriginal.1 _ hOriginal.2 ν hν
    (hMeasure r (hm₀.trans hr) x₀ hR hs t)
  intro b hb
  obtain ⟨s,hAdm,hT⟩ := hb
  obtain ⟨E,ht,hbLabel,k,f,h⟩ := hAdm
  obtain ⟨x,hx,hXhit⟩ := hT
  have hf := h.flight
  rw [←E.end_state] at hf
  have hStart := congrArg Prod.fst (pastPhase_eq (a:=(s,H.sphereState E.time R E.final)) hf)
  have hX : A.ι x = H.coverPoint x₀ E.start := by
    rw [ht,hbLabel] at hStart
    exact hXhit.trans hStart
  let a := E.final
  let j := extChartAt LabelPlaneModel a
  let z := j a
  have haSrc : a ∈ j.source := mem_extChartAt_source a
  have hz : z ∈ j.target := j.map_source haSrc
  have ha : j.symm z = E.final := j.left_inv haSrc
  obtain ⟨q,P,τ,X,hτ,hXz,hτC,hXC,hPC,hBeam,hCoord,hPhysical,hCols⟩ :=
    hChart h hs x ((hc₀.trans hr).trans_le hx) hX a z hz ha
  have hxFar : rp < ‖X z‖ := by rw [hXz]; exact (hp₀.trans hr).trans_le hx
  have hAX : A.ι (X z) ∈ (extChartAt STModel q).source := by
    have hY := hCoord.self_of_nhds
    change P (τ z,z) = extChartAt STModel q (A.ι (X z)) at hY
    rw [hτ] at hY
    have hP := hBeam.self_of_nhds.1
    rw [hY] at hP
    have hXeq : (extChartAt STModel q).symm (P (s,z)) = A.ι (X z) := by
      have hP' := hBeam.self_of_nhds.2
      change H.sphereRayEndpoint R E.time (s,j.symm z) =
        (extChartAt STModel q).symm (P (s,z)) at hP'
      have hPhys := hPhysical.self_of_nhds
      rw [hτ] at hPhys
      exact hP'.symm.trans hPhys
    exact hXeq ▸ (extChartAt STModel q).map_target hBeam.self_of_nhds.1
  have hPointwise := hPrices hR hs E.time a z q P τ X hz hxFar hAX
    (by rwa [hτ]) hτC hXC (by rwa [hτ]) hCoord
  obtain ⟨U,hu,haU,hUS,hF,hP⟩ := h.other_end_actual_global_hit_map_has_local_original_area_chart
    hs A proj T hOriginal.1 τ X hτ hτC hXC
      (((le_max_left _ _).trans hrp).trans_lt hxFar) hPhysical hPointwise
  refine ⟨U,hu,?_,?_,proj ∘ X,fderiv ℝ (proj ∘ X),?_,?_⟩
  · simpa only [a,hbLabel] using haU
  · simpa only [j,a,hbLabel] using hUS
  · simpa only [j,a,hbLabel,ht] using hF
  · simpa only [j,a,hbLabel,ht] using hP

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_forward_arrival_level_uniform_projected_area






