import integration_tod3.SpinActualTheConstructedPhysicalMetricChartsAreThemselvesTheSmoothManifoldUsedByTheDiracTests
import integration_tod3.SpinActualTheActualPositiveHalfRetainsItsOriginalGaussBookInEveryLiteralNativeChart
import C30RSeatSpin.OriginalPhysicalTheSameOrbitEndCutsFillOnlyTheTrueCompactFacesAndKeepAllOriginalUnboundedCollarsR3

/-! A genuine old physical scalar, in particular an unshifted logarithmic
end depth, is smooth in the same literal positive and negative charts
of the real double. This transports only a scalar coordinate, not a
physical Maxwell tensor. We prove smoothness from the old written chart,
not from the existence of a topological product alone. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Tod4 SpinClifford SpinEnd
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

universe u v
variable {M : Type u} {Q : Type v} [TopologicalSpace M] [TopologicalSpace Q]

def actualSpinOriginalScalarOnItsGenuineOpenSheet
    (U : Set M) (e : U≃ₜ Q) (g : Q→ℝ) (x : M) : ℝ := by
  classical
  exact if hx : x∈U then g (e ⟨x,hx⟩) else 0

theorem actual_spin_the_original_scalar_depth_is_smooth_in_each_unchanged_signed_sheet_chart
    (A : ActualSpatialMetricAtlas M) (P : ActualSpatialMetricAtlas Q)
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (e : U≃ₜ Q)
    (r : M≃ₜ M)
    (chart : ∀p : U,A.chart (r.symm p.val)=r.toOpenPartialHomeomorph.trans
      (actualSpinOriginalChartInThePositiveHalf U Uo e P p))
    (g : Q→ℝ) (T : Set Q) (To : IsOpen T) :
    letI : ChartedSpace SpaceModel M := A.actualSamePhysicalChartedSpace
    letI : ChartedSpace SpaceModel Q := P.actualSamePhysicalChartedSpace
    IsManifold CutModel ∞ M → IsManifold CutModel ∞ Q →
    ContMDiffOn CutModel RModel ∞ g T →
    ContMDiffOn CutModel RModel ∞ (actualSpinOriginalScalarOnItsGenuineOpenSheet U e g ∘ r)
      {x | ∃hx : r x∈U,e ⟨r x,hx⟩∈T} := by
  letI : ChartedSpace SpaceModel M := A.actualSamePhysicalChartedSpace
  letI : ChartedSpace SpaceModel Q := P.actualSamePhysicalChartedSpace
  change IsManifold CutModel ∞ M → IsManifold CutModel ∞ Q →
    ContMDiffOn CutModel RModel ∞ g T →
    ContMDiffOn CutModel RModel ∞ (actualSpinOriginalScalarOnItsGenuineOpenSheet U e g ∘ r)
      {x | ∃hx : r x∈U,e ⟨r x,hx⟩∈T}
  intro HM HQ old x hx
  letI : IsManifold CutModel ∞ M := HM
  letI : IsManifold CutModel ∞ Q := HQ
  obtain ⟨xp,xT⟩ := hx
  let p : U := ⟨r x,xp⟩
  let q := e p
  let E := P.chart q
  let I := ActualSpatialMetricAtlas.restrictOpenInclusion U Uo
  have incRight (z : U) : I.symm z.val=z := by
    have src : z∈I.source := by
      change z∈(Uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U→M)).source
      rw [Uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source]
      exact mem_univ z
    rw [←ActualSpatialMetricAtlas.restrictOpenInclusion_apply U Uo z]
    exact I.left_inv src
  have ch : A.chart x=r.toOpenPartialHomeomorph.trans
      (actualSpinOriginalChartInThePositiveHalf U Uo e P p) := by
    simpa only [p,Homeomorph.symm_apply_apply] using chart p
  have onChart (z : M) (hz : z∈(A.chart x).source) :
      ∃ h : r z∈U,e ⟨r z,h⟩∈E.source ∧ A.chart x z=E (e ⟨r z,h⟩) := by
    rw [ch] at hz
    have H : r z∈I.target ∩ I.symm ⁻¹' (e.toOpenPartialHomeomorph.trans E).source := hz.2
    have zu : r z∈U := (ActualSpatialMetricAtlas.restrictOpenInclusion_target U Uo) ▸ H.1
    have hin : I.symm (r z)∈(e.toOpenPartialHomeomorph.trans E).source := H.2
    rw [show I.symm (r z)=⟨r z,zu⟩ from incRight ⟨r z,zu⟩] at hin
    refine ⟨zu,hin.2,?_⟩
    rw [ch]
    change E (e (I.symm (r z)))=E (e ⟨r z,zu⟩)
    rw [show I.symm (r z)=⟨r z,zu⟩ from incRight ⟨r z,zu⟩]
  have Esource : q∈E.source := P.memSource q
  have Etarget : E q∈E.target := E.map_source Esource
  have xread : A.chart x x=E q := by
    obtain ⟨_,_,hx⟩:=onChart x (A.memSource x)
    exact hx
  have Cg : ContMDiffAt CutModel RModel ∞ g q :=
    (old q xT).contMDiffAt (To.mem_nhds xT)
  have inv : ContMDiffAt CutModel CutModel ∞ E.symm (E q) :=
    ((contMDiffOn_chart_symm (I:=CutModel) (x:=q)) _ Etarget).contMDiffAt
      (E.open_target.mem_nhds Etarget)
  have mid : ContMDiffAt CutModel RModel ∞ (g ∘ E.symm) (A.chart x x) := by
    rw [xread]
    have gAt : ContMDiffAt CutModel RModel ∞ g (E.symm (E q)) := (E.left_inv Esource).symm ▸ Cg
    exact gAt.comp (E q) inv
  have forward : ContMDiffAt CutModel CutModel ∞ (A.chart x) x :=
    ((contMDiffOn_chart (I:=CutModel) (x:=x)) x (A.memSource x)).contMDiffAt
      ((A.chart x).open_source.mem_nhds (A.memSource x))
  have sameGerm : (actualSpinOriginalScalarOnItsGenuineOpenSheet U e g ∘ r) =ᶠ[𝓝 x]
      ((g ∘ E.symm) ∘ A.chart x) := by
    filter_upwards [(A.chart x).open_source.eventually_mem (A.memSource x)] with z hz
    obtain ⟨zu,qs,row⟩:=onChart z hz
    change actualSpinOriginalScalarOnItsGenuineOpenSheet U e g (r z)=g (E.symm (A.chart x z))
    unfold actualSpinOriginalScalarOnItsGenuineOpenSheet
    rw [dite_eq_left zu,row,E.left_inv qs]
  exact ((mid.comp x forward).congr_of_eventuallyEq sameGerm).contMDiffWithinAt

#print axioms actual_spin_the_original_scalar_depth_is_smooth_in_each_unchanged_signed_sheet_chart
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
