import integration_tod3.StationaryActualAffineProductRead

/-! Smooth reader and writer of the actual affine-time product.
The spatial chart is the actual chart of the orbit quotient. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter
open scoped Manifold Topology ContDiff
noncomputable section

variable {N Q : Type*} [TopologicalSpace N] [TopologicalSpace Q]
  [ChartedSpace SpaceTimeModel N] [ChartedSpace SpaceModel Q]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) Q]

theorem actual_affineProduct_read_smooth
    (E : N ≃ ℝ×Q) (hE : ContMDiff (RModel.prod CutModel) STModel ∞ E.symm)
    (q : Q) (t : ℝ) (Ω : Set SpaceTimeModel)
    (hΩ : ∀ y∈Ω,(actualAxisRepack y).2∈(extChartAt CutModel q).target) :
    ContMDiffOn STModel STModel ∞ (actualAffineProductRead E q t) Ω := by
  let a : SpaceTimeModel→ℝ := fun y=>t+(actualAxisRepack y).1
  let b : SpaceTimeModel→SpaceModel := fun y=>(actualAxisRepack y).2
  let c := extChartAt CutModel q
  have aSmooth : ContMDiffOn STModel RModel ∞ a Ω := contMDiffOn_iff_contDiffOn.mpr
    ((contDiff_const.add (contDiff_fst.comp actualAxisRepack.contDiff)).contDiffOn)
  have bSmooth : ContMDiffOn STModel 𝓘(ℝ,SpaceModel) ∞ b Ω := contMDiffOn_iff_contDiffOn.mpr
    ((contDiff_snd.comp actualAxisRepack.contDiff).contDiffOn)
  have hj : ContMDiffOn STModel CutModel ∞ (fun y=>c.symm (b y)) Ω :=
    (contMDiffOn_extChartAt_symm q).comp bSmooth hΩ
  have eSmooth : ContMDiffOn (RModel.prod CutModel) STModel ∞ E.symm Set.univ :=
    hE.contMDiffOn
  exact eSmooth.comp (aSmooth.prodMk hj) (fun _ _=>mem_univ _)

theorem actual_affineProduct_write_smooth
    (E : N ≃ ℝ×Q) (hE : ContMDiff STModel (RModel.prod CutModel) ∞ E)
    (q : Q) (t : ℝ) (Ω : Set N)
    (hΩ : ∀ p∈Ω,(E p).2∈(extChartAt CutModel q).source) :
    ContMDiffOn STModel STModel ∞ (actualAffineProductWrite E q t) Ω := by
  let a : N→ℝ := fun p=>(E p).1-t
  let b : N→Q := fun p=>(E p).2
  let c := extChartAt CutModel q
  have aTime : ContMDiff RModel RModel ∞ (fun r : ℝ=>r-t) :=
    contMDiff_iff_contDiff.mpr (contDiff_id.sub contDiff_const)
  have aSmooth : ContMDiffOn STModel RModel ∞ a Ω :=
    (aTime.comp (contMDiff_fst.comp hE)).contMDiffOn
  have bSmooth : ContMDiffOn STModel CutModel ∞ b Ω := (contMDiff_snd.comp hE).contMDiffOn
  have cSmooth : ContMDiffOn STModel 𝓘(ℝ,SpaceModel) ∞ (fun p=>c (b p)) Ω :=
    contMDiffOn_extChartAt.comp bSmooth (fun p hp=>by
      change b p∈(chartAt SpaceModel q).source
      simpa only [extChartAt_source] using hΩ p hp)
  let u : ℝ→L[ℝ] SpaceTimeModel := actualAxisRepack.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ ℝ).prod (0:ℝ→L[ℝ] SpaceModel))
  let v : SpaceModel→L[ℝ] SpaceTimeModel := actualAxisRepack.symm.toContinuousLinearMap.comp
    ((0:SpaceModel→L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ SpaceModel))
  have us : ContMDiff RModel STModel ∞ u := contMDiff_iff_contDiff.mpr u.contDiff
  have vs : ContMDiff 𝓘(ℝ,SpaceModel) STModel ∞ v := contMDiff_iff_contDiff.mpr v.contDiff
  have U : ContMDiffOn STModel STModel ∞ (fun p=>u (a p)) Ω :=
    (us.comp_contMDiffOn aSmooth)
  have V : ContMDiffOn STModel STModel ∞ (fun p=>v (c (b p))) Ω :=
    (vs.comp_contMDiffOn cSmooth)
  have e : actualAffineProductWrite E q t=(fun p=>u (a p)+v (c (b p))) := by
    funext p
    change actualAxisRepack.symm (a p,c (b p)) =
      actualAxisRepack.symm (a p,0)+actualAxisRepack.symm (0,c (b p))
    rw [←map_add]
    congr 1
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  rw [e]
  exact U.add V

theorem actual_affineProduct_small_cell
    (q : SpaceModel) (W : Set SpaceTimeModel) (Wo : IsOpen W)
    (center : actualAxisRepack.symm (0,q)∈W) :
    ∃ r>0,actualAffineTimeCell q r⊆W := by
  let U := actualAxisRepack.symm ⁻¹' W
  have ho : IsOpen U := Wo.preimage actualAxisRepack.symm.continuous
  obtain ⟨r,rp,br⟩ := Metric.isOpen_iff.mp ho (0,q) center
  refine ⟨r,rp,?_⟩
  intro y hy
  have e : actualAxisRepack y∈Metric.ball (0,q) r := by
    change (actualAxisRepack y).1∈Ioo (-r) r ∧
      (actualAxisRepack y).2∈Metric.ball q r at hy
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨by simpa only [Real.dist_eq,sub_zero] using (abs_lt.mpr hy.1),
      Metric.mem_ball.mp hy.2⟩
  have T := br e
  change actualAxisRepack.symm (actualAxisRepack y)∈W at T
  rwa [ContinuousLinearEquiv.symm_apply_apply] at T

#print axioms actual_affineProduct_read_smooth
#print axioms actual_affineProduct_write_smooth
#print axioms actual_affineProduct_small_cell
end
end EMClassification.Tod3.ChartCovariance

