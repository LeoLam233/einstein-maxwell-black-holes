import TOD6_ACTUAL_OPEN_CELL_GEOMETRY_R2
import TOD6_ACTUAL_CUTOFF_BRANCH_FLUX_R2
import TOD6_SIGNED_GRAPH_GLUE_NORM_R2

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
open ActualSphereRay
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Original chart-cell ray integrand, with the genuine spherical
density only because the domain still uses Euclidean label measure. -/
def actualBeamBox_cutoffCost (R t : ℝ) (a : ActualEndUnitSphere) (w φ : M → ℝ)
    (c : SpaceModel) : ℝ :=
  let (s,z) := rayParameterFrame.symm c
  let y := (extChartAt LabelPlaneModel a).symm z
  let ray := fun u => H.sphereRayEndpoint R t (u,y)
  let D := fun u => canonicalPositionGram H R t u y
    (fderiv ℝ (writtenSphereLabel a) z (labelAxis 0))
    (fderiv ℝ (writtenSphereLabel a) z (labelAxis 1))
  w (ray s) * normalizedRayArea D s * H.raySphereDensity (R:=R) a t z * deriv (φ ∘ ray) s

/-- Signed change of variables from the actual regular projected
open-ray label cell. The critical parameters are still included
in the left integral and contribute exactly zero there. -/
theorem actualBeamBox_openCell_signedFlux {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {t : ℝ} (hs : H.GoodSphere R)
    (a : ActualEndUnitSphere) (p : M) (z₀ : SpaceTimeModel)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) {C : Set ActualEndUnitSphere} (hC : MeasurableSet C)
    {A : Set (ℝ × SpaceModel)} {W : Set M} (hW : MeasurableSet W)
    {b : SpaceModel → ℝ} {K : NNReal} (hb : LipschitzWith K b)
    (hBox : let e := extChartAt STModel p
      let J := fluxBoxFrame 1 (by norm_num)
      let Φ := fun q : ℝ × SpaceModel => e.symm (z₀+L (J q))
      W ⊆ Φ '' A ∧
      (∀ q ∈ A, z₀+L (J q) ∈ e.target) ∧
      (∀ q ∈ A, Φ q ∈ frontier (H.spherePast hR t) ↔ q.1 = b q.2) ∧
      (∀ q ∈ A, FutureTimelike H.g H.timeDirection (Φ q)
        (chartBackward p (Φ q) (L (eAxis 0)))))
    {w φ : M → ℝ} (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ)
    (hI : let e := extChartAt STModel p
      let F := fun y : SpaceTimeModel => z₀+L y
      let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
      let X := e.symm ∘ F
      let W := (F ⁻¹' e.target).indicator (fun y => w (X y) • chartGradient G (φ ∘ X) y)
      let J := fluxBoxFrame 1 (by norm_num)
      let Xb := fun x : SpaceModel => J (b x,x)
      Integrable (nullAreaGraphFluxDensity b (chartVolumeDensity G ∘ Xb)
        (fun y => J.symm (W (Xb y))))) :
    let e := extChartAt STModel p
    let F₀ := fun y : SpaceTimeModel => z₀+L y
    let P := H.actualBeamBoxWrite R t a p z₀ L
    let F := nullAreaGraphProjection ∘ P
    let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
    let X := e.symm ∘ F₀
    let V := (F₀ ⁻¹' e.target).indicator (fun y => w (X y) • chartGradient G (φ ∘ X) y)
    let J := fluxBoxFrame 1 (by norm_num)
    let Xb := fun x : SpaceModel => J (b x,x)
    let D := H.actualBeamBox_openCell (x₀:=x₀) hR t a C W
    let Reg := {c ∈ D | (fderiv ℝ F c).det ≠ 0}
    let v := nullAreaGraphFluxDensity b (chartVolumeDensity G ∘ Xb) (fun y => J.symm (V (Xb y)))
    IntegrableOn (H.actualBeamBox_cutoffCost R t a w φ) D ∧
    (∫ c in D, H.actualBeamBox_cutoffCost R t a w φ c) = (∫ x in F '' Reg, v x) ∧
    (∫ c in D, |H.actualBeamBox_cutoffCost R t a w φ c|) = (∫ x in F '' Reg, |v x|) ∧
    MeasurableSet (F '' Reg) := by
  let e := extChartAt STModel p
  let F₀ := fun y : SpaceTimeModel => z₀+L y
  let P := H.actualBeamBoxWrite R t a p z₀ L
  let F := nullAreaGraphProjection ∘ P
  let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
  let X := e.symm ∘ F₀
  let V := (F₀ ⁻¹' e.target).indicator (fun y => w (X y) • chartGradient G (φ ∘ X) y)
  let J := fluxBoxFrame 1 (by norm_num)
  let Xb := fun x : SpaceModel => J (b x,x)
  let ρ := chartVolumeDensity G ∘ Xb
  let V' := fun y => J.symm (V (Xb y))
  let q := fun c => P c 0
  let D := H.actualBeamBox_openCell (x₀:=x₀) hR t a C W
  let Reg := {c ∈ D | (fderiv ℝ F c).det ≠ 0}
  let Crit := {c ∈ D | (fderiv ℝ F c).det = 0}
  let v := nullAreaGraphFluxDensity b ρ V'
  let cost := H.actualBeamBox_cutoffCost R t a w φ
  obtain ⟨hD,hInj,hNull,hGeo⟩ := H.actualBeamBox_openCell_geometry (x₀:=x₀) hs a p z₀ L hC hW hBox
  have hDdet : MeasurableSet {x | (fderiv ℝ F x).det = 0} :=
    measurableSet_eq_fun (nullArea_projectedDet_measurable F) measurable_const
  have hR : MeasurableSet Reg := hD.inter hDdet.compl
  have hCr : MeasurableSet Crit := hD.inter hDdet
  have hDis : Disjoint Reg Crit := Set.disjoint_left.mpr (fun _ hx hy => hx.2 hy.2)
  have hUnion : Reg ∪ Crit = D := by
    ext c
    exact ⟨fun h => h.elim And.left And.left,fun h => by
      by_cases hdet : (fderiv ℝ F c).det = 0
      · exact Or.inr ⟨h,hdet⟩
      · exact Or.inl ⟨h,hdet⟩⟩
  have hReg (c : SpaceModel) (hc : c ∈ Reg) :
      ContDiffAt ℝ (1+1) F c ∧ ContDiffAt ℝ (1+1) q c ∧ (fderiv ℝ F c).det ≠ 0 := by
    have hh := (hGeo c hc.1).2.2.2.2
    exact ⟨nullAreaGraphProjection.contDiff.contDiffAt.comp c hh,
      (axisRead 0).contDiff.contDiffAt.comp c hh,hc.2⟩
  have hZero (c : SpaceModel) (hc : c ∈ Crit) : cost c = 0 := by
    let z := (rayParameterFrame.symm c).2
    let s := (rayParameterFrame.symm c).1
    have hFrame : rayParameterFrame (s,z) = c := by
      change rayParameterFrame (rayParameterFrame.symm c) = c
      exact rayParameterFrame.apply_symm_apply c
    obtain ⟨had,hp,hv,_,_⟩ := hGeo c hc.1
    have hh := H.actualBeamBox_areaProjection hs a hc.1.1 p z₀ L had hp hv
    dsimp only at hh
    rw [hFrame,hc.2,abs_zero,mul_zero] at hh
    let A := fun u : ℝ => canonicalPositionGram H R t u ((extChartAt LabelPlaneModel a).symm z)
      (fderiv ℝ (writtenSphereLabel a) z (labelAxis 0)) (fderiv ℝ (writtenSphereLabel a) z (labelAxis 1))
    have hSqrt : Real.sqrt (A s) = 0 := (mul_eq_zero.mp hh.2.symm).resolve_left hh.1.ne'
    change w _ * normalizedRayArea A s * _ * _ = 0
    change w _ * (Real.sqrt (A s) / Real.sqrt (A 0)) * _ * _ = 0
    rw [hSqrt,zero_div,mul_zero,zero_mul,zero_mul]
  have hPoint (E : OpenPartialHomeomorph SpaceModel SpaceModel)
      (c : SpaceModel) (he : (E : SpaceModel → SpaceModel) = F)
      (hc : c ∈ Reg) (hsE : c ∈ E.source) :
      |(fderiv ℝ F c).det| * nullAreaGraphFluxDensity (q ∘ E.symm) ρ V' (F c) = cost c := by
    let z := (rayParameterFrame.symm c).2
    let s := (rayParameterFrame.symm c).1
    have hFrame : rayParameterFrame (s,z) = c := by
      change rayParameterFrame (rayParameterFrame.symm c) = c
      exact rayParameterFrame.apply_symm_apply c
    obtain ⟨had,hp,hv,hb',_⟩ := hGeo c hc.1
    have hr := H.actualBeamBox_cutoff_branch_flux hs a hc.1.1 p z₀ L had hp hv
      (w:=w) hφ b E he (hFrame.symm ▸ hsE) (hFrame.symm ▸ hc.2) (hFrame.symm ▸ hb')
    dsimp only at hr
    rw [hFrame] at hr
    exact hr
  have hNil : volume (F '' (∅ : Set SpaceModel)) = 0 := by simp
  have h := nullArea_signedGraph_glue F q b ρ cost V' hR hCr (hInj.mono inter_subset_left)
    hDis hReg hNil hNull hI.integrableOn hZero hb.ae_differentiableAt
    (fun c hc => (hGeo c hc.1).2.2.2.1) hPoint
  rw [hUnion] at h
  have hNorm := nullArea_signedGraph_glue_norm F q b ρ cost V' hR hCr
    (hInj.mono inter_subset_left) hDis hReg hNil hNull hI.integrableOn hZero hb.ae_differentiableAt
    (fun c hc => (hGeo c hc.1).2.2.2.1) hPoint
  rw [hUnion] at hNorm
  have hMeas : MeasurableSet (F '' Reg) := by
    by_cases hne : Reg.Nonempty
    · obtain ⟨B,D,_,hD',_,_,hAll⟩ :=
        nullArea_regular_inverse_cover hR hne (hInj.mono inter_subset_left) hReg
      rw [← hAll,image_iUnion]
      exact MeasurableSet.iUnion (fun j => (hD' j).2.2.2.1)
    · rw [not_nonempty_iff_eq_empty.mp hne,image_empty]
      exact MeasurableSet.empty
  exact ⟨h.1,h.2.trans (nullArea_flux_drop_null_images volume F hNil hNull v).2,hNorm,hMeas⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualBeamBox_openCell_signedFlux
