import TOD6_OTHER_END_ACTUAL_COMPONENT_AREA_FORCES_INTRINSIC_PRESSURE_SMALL_R6
import TOD6_OTHER_END_ACTUAL_COMPONENT_PRESSURE_CONTINUOUS_ON_REAL_FAR_CARRIER_R7
import TOD6_OTHER_END_ACTUAL_ORIGINAL_FINITE_SITES_SAME_PROJ_AREA
import TOD6_OTHER_END_ACTUAL_PRESSURE_TWO_SIGNS_VANISH
import TOD6_OTHER_END_ACTUAL_REVERSED_TEST_SAME_TANGENT_PRICE_R2
open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff Matrix ENNReal
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace OriginalKIDEndContext
variable (Q : OriginalKIDEndContext (M:=M) (S:=S))
local notation "X" => OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)

/-- A pressure receipt is only needed on the chosen original component. -/
def OtherEndComponentPressure (x₀ : Q.raw.outside) (b : ℝ)
    (U : SpaceModel → SpaceModel) (P : X → ℝ) : Prop :=
  ∀ x : SpaceModel, b < ‖x‖ → Q.selectedEnd.R₀ < ‖x‖ → ∀ l : X,
    l.point = Q.selectedEnd.ι x → l.point ∉ Q.raw.outside →
    l ∈ closure {k | ∃ t ∈ Q.raw.cutComponent x₀, t.val = k.point} →
    ∃ e, OtherEndWrittenInwardPressureAt Q.selectedEnd.ι x e l.germ
      (fun y => (Q.endMetric y)⁻¹) U (P l)

/-- The slope constants apply to both literal constraints in every original room. -/
def OtherEndComponentPressureJets (U : SpaceModel → SpaceModel) (r C : ℝ) : Prop :=
  ∀ x : SpaceModel, r < ‖x‖ → ∀ l : X, ∀ D : OtherEndActualSignedCutRoom Q x l,
    let I := fun y => (Q.endMetric y)⁻¹
    ContDiffAt ℝ 1 (otherEndWrittenInwardPairing I D.f U) x ∧
    ContDiffAt ℝ 1 (otherEndWrittenInwardPairing I D.g U) x ∧
    (∀ w, fderiv ℝ D.f x w = 0 →
      |fderiv ℝ (otherEndWrittenInwardPairing I D.f U) x w| ≤ C*‖x‖^(-1-Q.selectedEnd.exponent)*‖w‖) ∧
    ∀ w, fderiv ℝ D.g x w = 0 →
      |fderiv ℝ (otherEndWrittenInwardPairing I D.g U) x w| ≤ C*‖x‖^(-1-Q.selectedEnd.exponent)*‖w‖

/-- From the original comparison spheres and both genuine jets, absolute
pressure tends uniformly to zero on this particular marked component.
There is no independent continuity, area or signed-pressure hypothesis. -/
theorem other_end_actual_component_intrinsic_pressure_tends_to_zero_from_same_jet_price
    (x₀ : Q.raw.outside) (hx₀ : x₀ ∈ Q.raw.cutInExterior)
    (r₀ t₀ : ℝ) (hDis : Disjoint (endTail Q.selectedEnd.ι r₀) (endTail Q.raw.selectedEnd.ι t₀))
    (U : SpaceModel → SpaceModel) (u₀ : SpaceModel)
    (hLim : Tendsto U (comap (fun x : SpaceModel => ‖x‖) atTop) (𝓝 u₀))
    (P : X → ℝ) (b r₂ C : ℝ) (hC : 0 < C)
    (hp : Q.OtherEndComponentPressure x₀ b U P) (hJ : Q.OtherEndComponentPressureJets U r₂ C) :
    ∀ ε > 0, ∃ B, ∀ y : SpaceModel, B < ‖y‖ → ∀ l : X,
      l.point = Q.selectedEnd.ι y → l.point ∉ Q.raw.outside →
      l ∈ closure {k | ∃ q ∈ Q.raw.cutComponent x₀, q.val = k.point} → |P l| < ε := by
  let H := Q.raw
  obtain ⟨R,⟨hrt,hG⟩,hG'⟩ :=
    (((eventually_gt_atTop t₀).and H.norm_actual_GoodSphere_and_rayRegion_eventually_from_original_end).and
      H.horizonTimeReverse.norm_actual_GoodSphere_and_rayRegion_eventually_from_original_end).exists
  have hR : H.R < R := hG.1.far
  obtain ⟨x,hx⟩ := NormedSpace.exists_lt_norm ℝ SpaceModel H.R
  let a₀ : ActualEndUnitSphere := ⟨EuclideanSpace.single (0:Fin 3) (1:ℝ),by
    rw [Metric.mem_sphere,dist_zero_right,PiLp.norm_single,Real.norm_eq_abs,abs_one]⟩
  have hB : IsCompact (range (H.actualSphereChart hR)) := isCompact_range (H.actualSphereChart_continuous hR)
  have hTail : ∀ q ∈ range (H.actualSphereChart hR), q.val ∈ endTail H.selectedEnd.ι H.R := by
    rintro _ ⟨w,rfl⟩
    exact ⟨R • w.val,by change H.R < ‖R • w.val‖; rw [H.actualSphereRadius_eq hR]; exact hR,
      (H.actualSphereChart_val hR w).symm⟩
  intro ε hε
  have hOne (V : SpaceModel → SpaceModel) (v₀ : SpaceModel) (p : X → ℝ)
      (hV : Tendsto V (comap (fun y : SpaceModel => ‖y‖) atTop) (𝓝 v₀))
      (hP : Q.OtherEndComponentPressure x₀ b V p) (hJet : Q.OtherEndComponentPressureJets V r₂ C) :
      ∃ B, ∀ y : SpaceModel, B < ‖y‖ → ∀ l : X, l.point = Q.selectedEnd.ι y →
      l.point ∉ Q.raw.outside → l ∈ closure {k | ∃ q ∈ Q.raw.cutComponent x₀, q.val = k.point} →
      p l < ε := by
    obtain ⟨c,_,hCont⟩ := Q.other_end_actual_intrinsic_pressure_continuous_on_same_far_carrier x₀ V b p hP
      r₂ (fun y hy l D => ⟨(hJet y hy l D).1,(hJet y hy l D).2.1⟩)
    let b' := max b c + 1
    have hC' : c < b' := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
    have hB' : b ≤ b' := (lt_add_of_le_of_pos (le_max_left b c) zero_lt_one).le
    obtain ⟨B,h⟩ := Q.other_end_actual_original_area_forces_intrinsic_pressure_small x₀ hx₀ x hx r₀ t₀ hDis
      hR hrt hG.1 hG'.1 a₀ hB hTail V v₀ hV p b' r₂ C hC
      (fun y hy => hP y (hB'.trans_lt hy)) hJet
      (fun r R' hr _ => hCont r R' (hC'.trans_le hr)) (ε/2) (by positivity)
    exact ⟨B,fun y hy l he ho hCl => (h y hy l he ho hCl).trans_eq (by ring)⟩
  obtain ⟨A,hA⟩ := hOne U u₀ P hLim hp hJ
  have hPN : Q.OtherEndComponentPressure x₀ b (fun y => -U y) (fun l => -P l) := by
    intro y hy hFar l he ho hCl
    obtain ⟨e,hp₁⟩ := hp y hy hFar l he ho hCl
    exact ⟨e,other_end_actual_intrinsic_pressure_negates_same_test_field _ _ _ _ _ _ _ hp₁⟩
  have hJN : Q.OtherEndComponentPressureJets (fun y => -U y) r₂ C := by
    intro y hy l D I
    obtain ⟨hf,hg,hf',hg'⟩ := hJ y hy l D
    obtain ⟨hn,hd⟩ := other_end_actual_reversed_test_pressure_keeps_same_tangent_price I D.f U y _ hf hf'
    obtain ⟨hn',hd'⟩ := other_end_actual_reversed_test_pressure_keeps_same_tangent_price I D.g U y _ hg hg'
    exact ⟨hn,hn',hd,hd'⟩
  obtain ⟨B,hB'⟩ := hOne (fun y => -U y) (-u₀) (fun l => -P l) hLim.neg hPN hJN
  refine ⟨max A B,?_⟩
  intro y hy l he ho hCl
  exact abs_lt.mpr ⟨(by linarith only [hB' y ((le_max_right A B).trans_lt hy) l he ho hCl]),
    hA y ((le_max_left A B).trans_lt hy) l he ho hCl⟩

end OriginalKIDEndContext
end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_component_intrinsic_pressure_tends_to_zero_from_same_jet_price
