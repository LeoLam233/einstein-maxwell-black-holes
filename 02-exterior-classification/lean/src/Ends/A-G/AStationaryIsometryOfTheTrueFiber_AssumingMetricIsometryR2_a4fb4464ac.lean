import Mathlib.Geometry.Manifold.Riemannian.Basic
open Set Filter Function Manifold MeasureTheory Bundle
open scoped Manifold Bundle Topology ContDiff ENNReal NNReal
namespace EMClassification.C30RSeatEnds
noncomputable section
variable {Y:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold 𝓘(ℝ,Y) 1 C]
local notation "Iang" => 𝓘(ℝ,Y)

/-- No metric-space isometry, geodesic completeness, or density of smooth
test curves is supplied.  The extended distances come from the lengths
of the actual continuously differentiable curves. -/
theorem a_smooth_stationary_group_preserving_the_true_inner_product_on_actual_tangent_spaces_preserves_all_its_native_path_lengths_and_the_induced_intrinsic_edistance
    (g:ContinuousRiemannianMetric Y (TangentSpace Iang : C→Type _))
    (P:ℝ→C→C)(group:∀s t x,P (s+t) x=P s (P t x))(zero:∀x,P 0 x=x)
    (reg:∀s,ContMDiff Iang Iang 1 (P s))
    (tensor:∀s x v,g.inner (P s x) (mfderiv Iang Iang (P s) x v) (mfderiv Iang Iang (P s) x v)=g.inner x v v):
    letI :RiemannianBundle (TangentSpace Iang : C→Type _):=⟨g.toRiemannianMetric⟩
    (∀s (f:ℝ→C),ContMDiff 𝓘(ℝ,ℝ) Iang 1 f→∀a b:ℝ,
      pathELength Iang (P s∘f) a b=pathELength Iang f a b) ∧
    ∀s x y,riemannianEDist Iang (P s x) (P s y)=riemannianEDist Iang x y:=by
  classical
  letI :RiemannianBundle (TangentSpace Iang : C→Type _):=⟨g.toRiemannianMetric⟩
  have en(s:ℝ)(x:C)(v:TangentSpace Iang x):‖mfderiv Iang Iang (P s) x v‖ₑ=‖v‖ₑ:=by
    have h:inner ℝ (mfderiv Iang Iang (P s) x v) (mfderiv Iang Iang (P s) x v)=inner ℝ v v:=tensor s x v
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    have hp:‖mfderiv Iang Iang (P s) x v‖=‖v‖:=by
      nlinarith [norm_nonneg (mfderiv Iang Iang (P s) x v),norm_nonneg v]
    have hn:‖mfderiv Iang Iang (P s) x v‖₊=‖v‖₊:=Subtype.ext hp
    exact congrArg (fun z:ℝ≥0=>(z:ℝ≥0∞)) hn
  have length(s:ℝ)(f:ℝ→C)(hf:ContMDiff 𝓘(ℝ,ℝ) Iang 1 f)(a b:ℝ):
      pathELength Iang (P s∘f) a b=pathELength Iang f a b:=by
    rw [pathELength_eq_lintegral_mfderiv_Icc,pathELength_eq_lintegral_mfderiv_Icc]
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t _
    change ‖mfderiv 𝓘(ℝ,ℝ) Iang (P s∘f) t 1‖ₑ=‖mfderiv 𝓘(ℝ,ℝ) Iang f t 1‖ₑ
    rw [mfderiv_comp t ((reg s).contMDiffAt.mdifferentiableAt one_ne_zero) (hf.contMDiffAt.mdifferentiableAt one_ne_zero)]
    exact en s (f t) (mfderiv 𝓘(ℝ,ℝ) Iang f t 1)
  have contract(s:ℝ)(x y:C):riemannianEDist Iang (P s x) (P s y)≤riemannianEDist Iang x y:=by
    by_contra! less
    obtain ⟨r,deep,shallow⟩:=exists_between less
    obtain ⟨f,hx,hy,sm,short,_,_⟩:=exists_lt_locally_constant_of_riemannianEDist_lt (I := Iang) deep (show (0:ℝ)<1 by norm_num)
    have tri:=riemannianEDist_le_pathELength (I := Iang) ((reg s).comp sm).contMDiffOn (congrArg (P s) hx) (congrArg (P s) hy) (show (0:ℝ)≤1 by norm_num)
    rw [length s f sm] at tri
    exact (not_lt_of_ge shallow.le) (tri.trans_lt short)
  refine ⟨length,fun s x y=>le_antisymm (contract s x y) ?_⟩
  simpa only [←group,neg_add_cancel,zero] using contract (-s) (P s x) (P s y)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_smooth_stationary_group_preserving_the_true_inner_product_on_actual_tangent_spaces_preserves_all_its_native_path_lengths_and_the_induced_intrinsic_edistance
