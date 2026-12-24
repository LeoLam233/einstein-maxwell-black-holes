import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
open Set Filter Function Manifold Bornology Bundle ContinuousLinearMap
open scoped Manifold Topology ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
variable {Y:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y][FiniteDimensional ℝ Y]

/-- The original positive physical angular form, rather than an unrelated
background norm, has bounded unit ellipsoid in every actual chart. -/
private theorem true_positive_finite_angular_form_has_bounded_unit_ellipsoid
    (L:Y→L[ℝ]Y→L[ℝ]ℝ)(positive:∀v:Y,v≠0→0<L v v):
    IsVonNBounded ℝ {v:Y|L v v<1}:=by
  classical
  let unit:=Metric.sphere (0:Y) 1
  have unit_normal(v:Y)(h:v≠0):(‖v‖⁻¹ • v)∈unit:=by
    have hn:=norm_pos_iff.mpr h
    change dist _ 0=1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']
  by_cases some:unit.Nonempty
  · obtain ⟨u,hu,least⟩:=(isCompact_sphere (0:Y) 1).exists_isMinOn some (f:=fun v:Y=>L v v) (L.continuous.clm_apply continuous_id).continuousOn
    have nz:u≠0:=by intro z;have h:dist u 0=1:=hu;rw [z,dist_self] at h;norm_num at h
    let m:=L u u
    have hm:0<m:=positive u nz
    let B:=max 1 m⁻¹+1
    refine (NormedSpace.isVonNBounded_ball ℝ Y B).subset ?_
    intro v inside
    change L v v<1 at inside
    change dist v 0<B
    rw [dist_zero_right]
    by_cases hv:v=0
    · rw [hv,norm_zero];dsimp [B];linarith [le_max_left (1:ℝ) m⁻¹]
    have hn:0<‖v‖:=norm_pos_iff.mpr hv
    let w:=‖v‖⁻¹ • v
    have restore:‖v‖ • w=v:=by simp [w,smul_smul,hn.ne']
    have charge:m*‖v‖^2≤L v v:=calc
      m*‖v‖^2≤L w w*‖v‖^2:=mul_le_mul_of_nonneg_right (least (unit_normal v hv)) (sq_nonneg _)
      _=L (‖v‖ • w) (‖v‖ • w):=by simp [pow_two];ring
      _=L v v:=by rw [restore]
    by_contra! large
    have a:1≤‖v‖:=le_trans (le_max_left _ _) (by linarith [show max 1 m⁻¹+1≤‖v‖ from large])
    have b:m⁻¹≤‖v‖:=le_trans (le_max_right _ _) (by linarith [show max 1 m⁻¹+1≤‖v‖ from large])
    have gain:1≤m*‖v‖:=calc
      1=m*m⁻¹:=(mul_inv_cancel₀ hm.ne').symm
      _≤m*‖v‖:=mul_le_mul_of_nonneg_left b hm.le
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (mul_nonneg hm.le hn.le)]
  · refine (NormedSpace.isVonNBounded_ball ℝ Y 1).subset ?_
    intro v _
    have z:v=0:=by by_contra ne;exact some ⟨_,unit_normal v ne⟩
    simpa [z] using (Metric.mem_ball_self (x:=(0:Y)) (show (0:ℝ)<1 by norm_num))

set_option backward.isDefEq.respectTransparency false in
/-- Realization of the metric bundle from native chart values. Both the
positive diagonal and the entire smooth two-slot matrix are supplied by
the very same original geometry; no global Riemannian structure is an
input. The tangent norm imposed by this construction need not equal the
fixed linear norm of the model plane. -/
theorem a_positive_physical_bilinear_form_read_smoothly_in_the_actual_angular_chart_at_each_point_yields_a_genuine_smooth_riemannian_metric_with_that_exact_inner_product
    {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold 𝓘(ℝ,Y) ∞ C]
    (γ:(p:C)→TangentSpace 𝓘(ℝ,Y) p→L[ℝ]TangentSpace 𝓘(ℝ,Y) p→L[ℝ]ℝ)
    (symm:∀p u v,γ p u v=γ p v u)(positive:∀p v,v≠0→0<γ p v v)
    (G:C→Y→Y→L[ℝ]Y→L[ℝ]ℝ)
    (reads:∀i p,p∈(chartAt Y i).source→∀u v,γ p u v=G i (chartAt Y i p)
      (mfderiv 𝓘(ℝ,Y) 𝓘(ℝ,Y) (chartAt Y i) p u) (mfderiv 𝓘(ℝ,Y) 𝓘(ℝ,Y) (chartAt Y i) p v))
    (smooth:∀i y,y∈(chartAt Y i).target→∀u v,ContDiffAt ℝ ∞ (fun z:Y=>G i z u v) y):
    ∃ g:ContMDiffRiemannianMetric 𝓘(ℝ,Y) ∞ Y (TangentSpace 𝓘(ℝ,Y) : C→Type _),g.inner=γ:=by
  classical
  let I:=𝓘(ℝ,Y)
  have bound(p:C): IsVonNBounded ℝ {v:TangentSpace I p|γ p v v<1}:=by
    change IsVonNBounded ℝ {v:Y|γ p v v<1}
    exact true_positive_finite_angular_form_has_bounded_unit_ellipsoid (Y:=Y) (γ p) (positive p)
  refine ⟨⟨γ,symm,positive,bound,?_⟩,rfl⟩
  intro i
  apply (contMDiffAt_hom_bundle _).2
  refine ⟨contMDiffAt_id,?_⟩
  let c:=chartAt Y i
  have hG:ContDiffOn ℝ ∞ (G i) c.target:=by
    apply contDiffOn_clm_apply.mpr
    intro u
    apply contDiffOn_clm_apply.mpr
    intro v y hy
    exact (smooth i y hy u v).contDiffWithinAt
  have mem:i∈c.source:=mem_chart_source Y i
  have gs:ContMDiffAt I 𝓘(ℝ,Y→L[ℝ]Y→L[ℝ]ℝ) ∞ (G i∘c) i:=
    (contMDiffAt_iff_contDiffAt.mpr (hG.contDiffAt (c.open_target.mem_nhds (c.map_source mem)))).comp i ((contMDiffOn_chart (I:=I) (x:=i)).contMDiffAt (c.open_source.mem_nhds mem))
  apply gs.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds mem] with x hx
  let tr:=trivializationAt Y (TangentSpace I : C→Type _) i
  have hb:x∈tr.baseSet:=by simpa only [tr,TangentBundle.trivializationAt_baseSet] using hx
  have iv(u:Y):mfderiv I I c x (tr.symm x u)=u:=by
    change mfderiv I I (extChartAt I i) x (tr.symm x u)=u
    rw [←TangentBundle.continuousLinearMapAt_trivializationAt hx]
    exact tr.linearMapAt_symm (R:=ℝ) hb u
  ext u v
  rw [inCoordinates_apply_eq₂ hb hb (Set.mem_univ _)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]
  exact (show γ x (tr.symm x u) (tr.symm x v)=G i (c x) u v by rw [reads i x hx,iv,iv])

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_positive_physical_bilinear_form_read_smoothly_in_the_actual_angular_chart_at_each_point_yields_a_genuine_smooth_riemannian_metric_with_that_exact_inner_product
