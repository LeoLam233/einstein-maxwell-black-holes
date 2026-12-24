import C30RSeatEndsPhysicalAreaOfAngleAtlas
import NULL_AREA_ANY_LABEL_GRAM_R2
open Set Filter Function Topology MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
/-- A genuine physical smooth angular chart has strictly positive, not only
continuous, density. The derivative of its true inverse is injective by the
open angular chart identity. Thus these same branch charts admit division
by their own area density for the degree-one test. -/
theorem the_original_positive_screen_pays_strict_determinant_and_full_two_metric_density_in_each_of_its_genuine_working_angular_charts
    {X:Type*}[TopologicalSpace X][ChartedSpace (ℝ×ℝ) X][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ X]
    (H:ClassificationInput (M:=M) (S:=S))(q:X→M)(e:OpenPartialHomeomorph X LabelPlane)
    (z:LabelPlane)(hz:z∈e.target):
    let I:=𝓘(ℝ,ℝ×ℝ);let K:=𝓘(ℝ,LabelPlane);let x:=e.symm z
    let G:=spherePairMatrix (E:=SpaceTimeModel) (H.g (q x)) (mfderiv K STModel (q∘e.symm) z)
    ContMDiffAt I STModel ∞ q x→ContMDiffAt I K ∞ e x→ContMDiffAt K I ∞ e.symm z→
    (∀u:TangentSpace I x,u≠0→0<H.actualOrdinarySectionForm q x u u)→
    0<G.det ∧ 0<Real.sqrt |G.det|:=by
  intro I K x G qs es vs pos
  let D:LabelPlane→L[ℝ]SpaceTimeModel:=mfderiv K STModel (q∘e.symm) z
  let B:LabelPlane→L[ℝ]LabelPlane→L[ℝ]ℝ:=(ContinuousLinearMap.precomp ℝ D).comp ((H.g (q x)).comp D)
  have form(v u:LabelPlane):B v u=H.g (q x) (D v) (D u):=rfl
  let W:LabelPlane→L[ℝ](ℝ×ℝ):=mfderiv K I e.symm z
  have ij:Injective W:=by
    have eq:e∘e.symm=ᶠ[𝓝 z]id:=by filter_upwards [e.open_target.mem_nhds hz] with u h;exact e.right_inv h
    have fd:MDifferentiableAt I K e (e.symm z):=es.mdifferentiableAt (by decide)
    have rd:MDifferentiableAt K I e.symm z:=vs.mdifferentiableAt (by decide)
    have a:=eq.mfderiv_eq (I:=K) (I':=K)
    rw [mfderiv_id] at a
    have idr(u:LabelPlane):mfderiv I K e x (W u)=u:=by
      have m:=mfderiv_comp_apply (I:=K) (I':=I) (I'':=K)
        (f:=(e.symm:LabelPlane→X)) (g:=(e:X→LabelPlane)) z fd rd u
      exact m.symm.trans (DFunLike.congr_fun a u)
    intro u v h
    exact (idr u).symm.trans ((congrArg (mfderiv I K e x) h).trans (idr v))
  have sym(v u:LabelPlane):B v u=B u v:=actualMetric_symmetry H.g H.lorentz (q x) _ _
  have HP(v:LabelPlane)(v0:v≠0):0<B v v:=by
    have w0:W v≠0:=fun h=>v0 (ij (h.trans W.map_zero.symm))
    have chain:D v=mfderiv I STModel q x (W v):=mfderiv_comp_apply z (qs.mdifferentiableAt (by decide)) (vs.mdifferentiableAt (by decide)) v
    rw [form,chain];exact pos _ w0
  have basis0:labelAxis 0≠0:=by intro h;have b:=congrArg (fun u:LabelPlane=>u 0) h;simp [labelAxis] at b
  have basis2(c:ℝ):labelAxis 1-c • labelAxis 0≠0:=by intro h;have b:=congrArg (fun u:LabelPlane=>u 1) h;simp [labelAxis] at b
  have d:=rayGramDet_positive_of_residual B sym HP basis0 basis2
  have written:G.det=rayGramDet (B (labelAxis 0) (labelAxis 0)) (B (labelAxis 0) (labelAxis 1)) (B (labelAxis 1) (labelAxis 1)):=by
    rw [Matrix.det_fin_two]
    change B _ _ * B _ _ - B (labelAxis 0) (labelAxis 1) * B (labelAxis 1) (labelAxis 0)=_
    rw [sym (labelAxis 1) (labelAxis 0)]
    simp only [rayGramDet]
  rw [written,abs_of_pos d]
  exact ⟨d,Real.sqrt_pos.mpr d⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_positive_screen_pays_strict_determinant_and_full_two_metric_density_in_each_of_its_genuine_working_angular_charts
