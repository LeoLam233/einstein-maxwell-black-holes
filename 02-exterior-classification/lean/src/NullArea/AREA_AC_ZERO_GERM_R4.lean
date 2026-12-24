import RAY_ACTUAL_BEAM_AT_ZERO_R2
import NULL_AREA_AFFINE_ABS_REGULARITY_R2
import NULL_AREA_ACTUAL_LABEL_AREA_MONOTONE

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput.ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {s : ℝ}
    {F : ℝ × SpaceModel → GeodesicState} {a v w : SpaceModel}

theorem beamGram_contDiffAt (hF : ContDiffAt ℝ (1+1) F (s,a))
    (hp : (F (s,a)).1 ∈ (extChartAt STModel p).target) :
    ContDiffAt ℝ 1 (beamGram H p F a v w) s := by
  let g : ℝ → ℝ × SpaceModel := fun t => (t,a)
  have hg : ContDiffAt ℝ 1 g s := contDiffAt_id.prodMk contDiffAt_const
  have hF' : ContDiffAt ℝ 1 (fun b => (F b).1) (g s) :=
    hF.fst.of_le (show (1 : WithTop ℕ∞) ≤ 1+1 by decide)
  have hX : ContDiffAt ℝ 1 (fun t => (F (g t)).1) s := hF'.comp s hg
  have hB' : ContDiffAt ℝ 1 (chartB (coordTensor H.g p)) (F (g s)).1 :=
    ((actualChartB_smooth H.g H.g_smooth p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hp)).of_le (by simp)
  have hB : ContDiffAt ℝ 1 (fun t => chartB (coordTensor H.g p) (F (g t)).1) s :=
    by
      have hComp := hB'.comp s hX
      exact hComp
  have hD : ContDiffAt ℝ 1 (fun t => fderiv ℝ F (g t)) s :=
    hF.fderiv_right_succ.comp s hg
  have hJ (u : SpaceModel) : ContDiffAt ℝ 1 (fun t => (fderiv ℝ F (g t) (0,u)).1) s :=
    (hD.clm_apply contDiffAt_const).fst
  have hP (u v : SpaceModel) : ContDiffAt ℝ 1 (fun t => chartB (coordTensor H.g p) (F (g t)).1
      (fderiv ℝ F (g t) (0,u)).1 (fderiv ℝ F (g t) (0,v)).1) s :=
    (hB.clm_apply (hJ u)).clm_apply (hJ v)
  unfold beamGram rayGramDet
  exact ((hP v v).mul (hP w w)).sub ((hP v w).mul (hP v w))

/-- Close the s=0 germ independently of the open-ray chart argument.
The initial physical Gram is strictly positive, so its square root
already has a signed C¹ representative near the initial sphere. -/
theorem normalizedArea_zero_germ {x₀ : H.outside} {R : ℝ} {hR : H.R < R}
    (E : H.ActualSphereRay x₀ hR) (hs : H.GoodSphere R)
    {v w : SpaceModel} (hv : inner ℝ E.final.val v = 0) (hw : inner ℝ E.final.val w = 0)
    (h₀ : 0 < canonicalPositionGram H R E.time 0 E.final v w) :
    let D := fun r => canonicalPositionGram H R E.time r E.final v w
    ∃ J : ℝ → ℝ, ContDiffAt ℝ 1 J 0 ∧
      normalizedRayArea D =ᶠ[𝓝[Ici 0] 0] (fun t => ‖J t‖) := by
  let D := fun r => canonicalPositionGram H R E.time r E.final v w
  obtain ⟨q,F,hF⟩ := E.zero_position_beam hs
  have hp := (hF.flight.self_of_nhds le_rfl E.final.property).1
  let B := beamGram H q F E.final.val v w
  have hB : ContDiffAt ℝ 1 B 0 := beamGram_contDiffAt hF.smooth hp
  have hEq : D 0 = B 0 := hF.canonicalGram_eq le_rfl hv hw
  have hb₀ : 0 < B 0 := hEq ▸ h₀
  refine ⟨fun t => Real.sqrt (B t) / Real.sqrt (D 0),
    (hB.sqrt hb₀.ne').div contDiffAt_const (Real.sqrt_pos.mpr h₀).ne',?_⟩
  filter_upwards [hF.canonicalGram_germ_nonneg hv hw] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  change Real.sqrt (D t) / Real.sqrt (D 0) = _
  change D t = B t at ht
  rw [ht]

end ClassificationInput.ActualSphereRay
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualSphereRay.beamGram_contDiffAt
#print axioms EMClassification.ClassificationInput.ActualSphereRay.normalizedArea_zero_germ
