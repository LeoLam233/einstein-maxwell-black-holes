import GEODESIC_ACTUAL_NORMAL_STATION
import DOC_ACTUAL_PROPER_FREE_ACTION_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Realize a tangent to the given initial cut by a genuine arc
through that cut, inside the original DOC and with the exact written
endpoint derivative used by the normal separation first variation. -/
theorem ClassificationInput.original_cut_written_variation
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (x : S)
    (hx : H.cut.inclusion x ∈ (extChartAt STModel p).source)
    (hxD : H.cut.inclusion x ∈ H.outside) (v : SpaceModel) :
    ∃ c : ℝ → SpaceTimeModel,
      c 0 = extChartAt STModel p (H.cut.inclusion x) ∧
      HasDerivAt c (chartForward p (H.cut.inclusion x)
        (mfderiv CutModel STModel H.cut.inclusion x v)) 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), (extChartAt STModel p).symm (c t) ∈ range H.cut.inclusion ∩ H.outside := by
  let d := extChartAt CutModel x
  let e := extChartAt STModel p
  let a := d x
  let l := fun t : ℝ => a + t • v
  let j := H.cut.inclusion
  let c := e ∘ j ∘ d.symm ∘ l
  have hxS : x ∈ d.source := mem_extChartAt_source x
  have ha : a ∈ d.target := d.map_source hxS
  have hzero : l 0 = a := by simp only [l,zero_smul,add_zero]
  have hret : d.symm a = x := d.left_inv hxS
  have hL : HasDerivAt l v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add a
  have hI₀ := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I:=CutModel) (x:=x) hxS
  have hR : Set.range CutModel = Set.univ := by simp [CutModel]
  rw [hR,mfderivWithin_univ] at hI₀
  have hI : mfderiv CutModel CutModel d.symm a v = v := by
    have he := DFunLike.congr_fun hI₀ (show TangentSpace CutModel x from v)
    have hDx := mfderiv_extChartAt_self (I:=CutModel) (x:=x)
    rw [ContinuousLinearMap.comp_apply,hDx] at he
    exact he
  have hd := ((contMDiffOn_extChartAt_symm x).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds ha) :
      ContMDiffAt CutModel CutModel ∞ d.symm a).mdifferentiableAt (by simp)
  have hj : MDifferentiableAt CutModel STModel j (d.symm a) := by
    rw [hret]; exact H.cut.smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hE : MDifferentiableAt STModel STModel e (j (d.symm a)) := by
    rw [hret]
    exact mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hx)
  have hJd := hj.comp a hd
  have hW := hE.comp a hJd
  have hD : fderiv ℝ (e ∘ j ∘ d.symm) a v = chartForward p (j x) (mfderiv CutModel STModel j x v) := by
    have hm := mfderiv_comp_apply a hE hJd (show TangentSpace CutModel a from v)
    have hjd := mfderiv_comp_apply a hj hd (show TangentSpace CutModel a from v)
    change mfderiv CutModel STModel (e ∘ j ∘ d.symm) a v =
      mfderiv STModel STModel e (j (d.symm a))
        (mfderiv CutModel STModel (j ∘ d.symm) a v) at hm
    change mfderiv CutModel STModel (j ∘ d.symm) a v =
      mfderiv CutModel STModel j (d.symm a) (mfderiv CutModel CutModel d.symm a v) at hjd
    rw [hjd,hI,hret] at hm
    exact (show fderiv ℝ (e ∘ j ∘ d.symm) a v =
      mfderiv CutModel STModel (e ∘ j ∘ d.symm) a v from
      congrArg (fun z : SpaceModel →L[ℝ] SpaceTimeModel => z v) mfderiv_eq_fderiv.symm).trans hm
  have hD' := (hW.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL hzero.symm)
  have hc : HasDerivAt c (chartForward p (j x) (mfderiv CutModel STModel j x v)) 0 := by
    change HasDerivAt c (fderiv ℝ (e ∘ j ∘ d.symm) a v) 0 at hD'
    rwa [hD] at hD'
  refine ⟨c,?_,hc,?_⟩
  · simp only [c,Function.comp_apply,hzero,hret,e,j]
  have hC : ContinuousAt (j ∘ d.symm ∘ l) 0 :=
    (hj.continuousAt.comp_of_eq hd.continuousAt rfl).comp_of_eq hL.continuousAt hzero
  have hCtr : (j ∘ d.symm ∘ l) 0 = j x := by simp only [Function.comp_apply,hzero,hret]
  have hCtrS : (j ∘ d.symm ∘ l) 0 ∈ e.source := by rw [hCtr]; exact hx
  have hCtrD : (j ∘ d.symm ∘ l) 0 ∈ H.outside := by rw [hCtr]; exact hxD
  filter_upwards [hC.eventually ((isOpen_extChartAt_source p).mem_nhds hCtrS),
    hC.eventually (H.actualOutside_isOpen.mem_nhds hCtrD)] with t ht htD
  change e.symm (e (j (d.symm (l t)))) ∈ range j ∩ H.outside
  have ht' : j (d.symm (l t)) ∈ e.source := ht
  rw [e.left_inv ht']
  exact ⟨mem_range_self _,htD⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_cut_written_variation
