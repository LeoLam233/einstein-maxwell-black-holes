import TOD6_HORIZON_ACTUAL_BOX_TRANSVERSE_TO_ANY_TIMELIKE_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_LOCAL_OBSERVER_SUPPLY

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- True old written defining function pulled to a new original
point-centered affine chart. The old proper graph is not resampled. -/
def ClassificationInput.ActualHorizonGraphBox.definingInActualTimelikeAffine
    {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}
    (D : H.ActualHorizonGraphBox p V) (q : M)
    (L : (SpaceModel × ℝ) →L[ℝ] SpaceTimeModel) (c : SpaceModel × ℝ)
    (y : SpaceModel × ℝ) : ℝ :=
  horizonActualGraphDefining D.b (D.L.symm
    (H.rechart q p (extChartAt STModel q p+L (y-c)) - extChartAt STModel p p))

theorem ClassificationInput.ActualHorizonGraphBox.actual_rechosen_affine_defining_regular
    {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}
    (D : H.ActualHorizonGraphBox p V) (hD : D.OriginalSmoothPhysicalHorizon)
    (q : M) (hq : p ∈ (extChartAt STModel q).source)
    (L : (SpaceModel × ℝ) →L[ℝ] SpaceTimeModel) (c : SpaceModel × ℝ)
    (hTime : chartB (coordTensor H.g q) (extChartAt STModel q p) (L (0,1)) (L (0,1)) < 0) :
    let f := D.definingInActualTimelikeAffine q L c
    f c = 0 ∧ ContDiffAt ℝ ∞ f c ∧ fderiv ℝ f c (0,1) ≠ 0 := by
  let z := extChartAt STModel p p
  let z' := extChartAt STModel q p
  let a : SpaceModel × ℝ → SpaceTimeModel := fun y => z'+L (y-c)
  let R := H.rechart q p
  let b := fun y => D.L.symm (R (a y)-z)
  let d := horizonActualGraphDefining D.b
  have ha : a c = z' := by simp [a]
  have hR : R z' = z := H.rechart_val hq p
  have hb : b c = 0 := by simp only [b,ha,hR,sub_self,map_zero]
  have hRsm : ContDiffAt ℝ ∞ R z' := by
    have hp : ((phaseOut q (z',0)).1) ∈ (extChartAt STModel p).source := by
      change (extChartAt STModel q).symm z' ∈ (extChartAt STModel p).source
      rw [(extChartAt STModel q).left_inv hq]
      exact mem_extChartAt_source p
    have h := H.horizon_generator_rechart_contDiffAt_infty q p
      (v:=(z',0)) ((extChartAt STModel q).map_source hq) hp
    have hP : ContDiffAt ℝ ∞ (fun x : SpaceTimeModel => (x,(0:SpaceTimeModel))) z' :=
      contDiffAt_id.prodMk contDiffAt_const
    exact (h.comp z' hP).fst
  have haC : ContDiffAt ℝ ∞ a c :=
    contDiffAt_const.add (L.contDiff.contDiffAt.comp c (contDiffAt_id.sub contDiffAt_const))
  have hRa : ContDiffAt ℝ ∞ R (a c) := by rwa [ha]
  have hbC : ContDiffAt ℝ ∞ b c :=
    D.L.symm.contDiff.contDiffAt.comp c ((hRa.comp c haC).sub contDiffAt_const)
  have hOld := hD
  obtain ⟨r,hr,hSmooth,_⟩ := hOld
  have hB := hSmooth.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hProj : nullAreaGraphProjection (0:SpaceTimeModel) = 0 := map_zero _
  have hB' : ContDiffAt ℝ ∞ D.b (nullAreaGraphProjection (0:SpaceTimeModel)) := by rwa [hProj]
  have hdC : ContDiffAt ℝ ∞ d (0:SpaceTimeModel) :=
    (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0).contDiff.contDiffAt.sub
      (hB'.comp 0 nullAreaGraphProjection.contDiff.contDiffAt)
  have h₀ : d (b c) = 0 := by simp only [hb,d,horizonActualGraphDefining,PiLp.zero_apply,map_zero,D.center,sub_self]
  have hdC' : ContDiffAt ℝ ∞ d (b c) := by rwa [hb]
  have hComp := hdC'.comp c hbC
  have hAe : a = fun y => (z'-L c)+L y := by
    funext y
    change z'+L (y-c) = (z'-L c)+L y
    rw [map_sub]
    abel
  have hIn : HasFDerivAt a L c := by
    rw [hAe]
    exact (L.hasFDerivAt (x:=c)).const_add (z'-L c)
  have hRJ : HasFDerivAt R (fderiv ℝ R z') (a c) := by
    rw [ha]
    exact (hRsm.differentiableAt (by simp)).hasFDerivAt
  have hT : HasFDerivAt b (D.L.symm.toContinuousLinearMap.comp ((fderiv ℝ R z').comp L)) c :=
    (D.L.symm.toContinuousLinearMap.hasFDerivAt (x:=R (a c)-z)).comp c
      ((hRJ.comp c hIn).sub_const z)
  have hDefJ : HasFDerivAt d (fderiv ℝ d 0) (b c) := by
    rw [hb]
    exact (hdC.differentiableAt (by simp)).hasFDerivAt
  have hDchain := hDefJ.comp c hT
  let w := fderiv ℝ R z' (L (0,1))
  have hw : chartB (coordTensor H.g p) z w w < 0 := by
    have hI := (H.rechart_iso hq (mem_extChartAt_source p)).pair (L (0,1)) (L (0,1))
    change chartB (coordTensor H.g p) (R z') w w =
      chartB (coordTensor H.g q) z' (L (0,1)) (L (0,1)) at hI
    rw [hR] at hI
    exact hI.trans_lt hTime
  change d (b c) = 0 ∧ ContDiffAt ℝ ∞ (d ∘ b) c ∧ fderiv ℝ (d ∘ b) c (0,1) ≠ 0
  refine ⟨h₀,hComp,?_⟩
  rw [hDchain.fderiv]
  exact D.original_horizon_graph_transverse_to_timelike hD w hw

end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.actual_rechosen_affine_defining_regular
