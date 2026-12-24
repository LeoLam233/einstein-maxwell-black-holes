import NULL_AREA_RESTRICTED_LABEL_GRAM_READ
import NULL_AREA_TRUE_WRITTEN_RAY_JET_R2
import NULL_AREA_PROJECTED_BEAM_AXES_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput.ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
  {R : ℝ} {hR : H.R < R} {E : H.ActualSphereRay x₀ hR}
  {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}

/-- The same local map whose physical endpoint is the original
geodesic also has precisely its null affine tangent and orthogonal
label variations, before changing to any requested graph box. -/
theorem Shot.actualLabelBeam_columns (h : E.Shot E.start s k f) (hs : H.GoodSphere R)
    (a : ActualEndUnitSphere) (z : LabelPlane)
    (hz : z ∈ (extChartAt LabelPlaneModel a).target)
    (ha : (extChartAt LabelPlaneModel a).symm z = E.final) :
    ∃ p : M, ∃ P : ℝ × LabelPlane → SpaceTimeModel, ContDiffAt ℝ (1+1) P (s,z) ∧
      (∀ᶠ c in 𝓝 (s,z), P c ∈ (extChartAt STModel p).target ∧
        H.sphereRayEndpoint R E.time (c.1,(extChartAt LabelPlaneModel a).symm c.2) =
          (extChartAt STModel p).symm (P c)) ∧
      let V := fun i => fderiv ℝ P (s,z) (rayParameterFrame.symm ((EuclideanSpace.basisFun (Fin 3) ℝ) i))
      let QMetric := chartB (coordTensor H.g p) (P (s,z))
      V 0 = -chartForward p (H.coverPoint x₀ E.start) k ∧
        QMetric (V 0) (V 0) = 0 ∧ (∀ i : Fin 2, QMetric (V 0) (V i.succ) = 0) ∧
        canonicalPositionGram H R E.time s E.final
          (fderiv ℝ (writtenSphereLabel a) z (labelAxis 0))
          (fderiv ℝ (writtenSphereLabel a) z (labelAxis 1)) =
          rayGramDet (QMetric (V 1) (V 1)) (QMetric (V 1) (V 2)) (QMetric (V 2) (V 2)) := by
  obtain ⟨p,F,hF,hfv,hnear,hNull,hOrth,hTime⟩ := h.beam_label_null_pair hs
  let b : ℝ × LabelPlane := (s,z)
  let J : ℝ × LabelPlane → ℝ × SpaceModel := fun c => (c.1,writtenSphereLabel a c.2)
  have hlabel : writtenSphereLabel a z = E.final.val := congrArg Subtype.val ha
  have hJb : J b = (s,E.final.val) := by simp [J,b,hlabel]
  have hZ : ContDiffAt ℝ (1+1) (writtenSphereLabel a) b.2 := writtenSphereLabel_smooth a hz
  have hS : ContDiffAt ℝ (1+1) (Prod.snd : ℝ × LabelPlane → LabelPlane) b := contDiffAt_snd
  have hJ : ContDiffAt ℝ (1+1) J b := contDiffAt_fst.prodMk (hZ.comp b hS)
  let P := restrictedLabelBeam F a
  have hP : ContDiffAt ℝ (1+1) P b := by
    change ContDiffAt ℝ (1+1) (Prod.fst ∘ F ∘ J) b
    exact contDiffAt_fst.comp b (((hJb.symm ▸ hF) : ContDiffAt ℝ (1+1) F (J b)).comp b hJ)
  have hg : ∀ᶠ c in 𝓝 b, P c ∈ (extChartAt STModel p).target ∧
      H.sphereRayEndpoint R E.time (c.1,(extChartAt LabelPlaneModel a).symm c.2) =
        (extChartAt STModel p).symm (P c) := by
    rw [← hJb] at hnear
    filter_upwards [hJ.continuousAt.eventually hnear] with c hc
    let y := (extChartAt LabelPlaneModel a).symm c.2
    obtain ⟨hp,hFl⟩ := hc y.property
    exact ⟨hp,congrArg Prod.fst (pastPhase_eq (a:=(c.1,H.sphereState E.time R y)) hFl)⟩
  refine ⟨p,P,hP,hg,?_⟩
  have hFd : DifferentiableAt ℝ F (b.1,writtenSphereLabel a b.2) := by
    change DifferentiableAt ℝ F (J b)
    rw [hJb]
    exact hF.differentiableAt (by decide)
  have ht : HasDerivAt (fun r => (F (r,writtenSphereLabel a b.2)).1)
      (-(F (b.1,writtenSphereLabel a b.2)).2) b.1 := by
    simpa only [b,hlabel] using hTime
  obtain ⟨h0,h1⟩ := nullArea_restrictedBeam_columns F a hz hFd ht
  let V := fun i => fderiv ℝ P b (rayParameterFrame.symm ((EuclideanSpace.basisFun (Fin 3) ℝ) i))
  let v := fun i => fderiv ℝ (writtenSphereLabel a) z (labelAxis i)
  let Z := F (s,E.final.val)
  let B := chartB (coordTensor H.g p) (P b)
  have hV₀ : V 0 = -Z.2 := by simpa only [V,P,b,hlabel,Z] using h0
  have hVi (i : Fin 2) : V i.succ = (fderiv ℝ F (s,E.final.val) (0,v i)).1 := by
    simpa only [V,P,b,hlabel,v] using h1 i
  have hVal : P b = Z.1 := by
    change (F (J b)).1 = _
    rw [hJb]
  have hB : B = chartB (coordTensor H.g p) Z.1 := congrArg (chartB (coordTensor H.g p)) hVal
  change V 0 = _ ∧ B (V 0) (V 0) = 0 ∧ (∀ i : Fin 2, B (V 0) (V i.succ) = 0) ∧ _
  refine ⟨hV₀.trans (congrArg (fun z : GeodesicState => -z.2) hfv),?_,?_,?_⟩
  · rw [hV₀,hB]
    simpa only [Z,map_neg,neg_apply,neg_neg] using hNull
  · intro i
    have ho := writtenSphereLabel_deriv_tangent a hz (labelAxis i)
    rw [hlabel] at ho
    have hOr : chartB (coordTensor H.g p) Z.1 Z.2 ((fderiv ℝ F (s,E.final.val) (0,v i)).1) = 0 :=
      hOrth _ ho
    rw [hV₀,hVi,hB,map_neg,neg_apply,hOr,neg_zero]
  · have hPos : PositionBeamAt H R E.time s E.final p F :=
      ⟨hF,hnear.mono fun c hc _ hu => ⟨(hc hu).1,⟨(phaseOut p (F c)).2,(hc hu).2⟩⟩⟩
    exact nullArea_restrictedLabel_canonicalGram hPos h.pos.le a z hz hlabel

end ClassificationInput.ActualSphereRay
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.actualLabelBeam_columns
