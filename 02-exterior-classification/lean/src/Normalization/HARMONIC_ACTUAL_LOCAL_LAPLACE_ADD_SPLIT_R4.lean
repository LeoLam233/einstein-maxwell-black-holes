import TOD2_NORM_HARMONIC_ACTUAL_ANCHORED_LOCAL_RIGHT_INVERSE_R7

/-! Classical Laplacian respects the very same local decomposition,
including the harmless (but fixed) anchoring constant. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem norm_actual_graph_dir_add_at
    (f g:SpaceModel→ℝ) (x v:SpaceModel) (F:DifferentiableAt ℝ f x)
    (G:DifferentiableAt ℝ g x) :
    graphDir v (fun z=>f z+g z) x=graphDir v f x+graphDir v g x := by
  unfold graphDir
  change fderiv ℝ (f+g) x v=fderiv ℝ f x v+fderiv ℝ g x v
  rw [(F.hasFDerivAt.add G.hasFDerivAt).fderiv]
  rfl

theorem norm_actual_graph_dir_sub_const_at
    (f:SpaceModel→ℝ) (c:ℝ) (x v:SpaceModel) (F:DifferentiableAt ℝ f x) :
    graphDir v (fun z=>f z-c) x=graphDir v f x := by
  unfold graphDir
  rw [(F.hasFDerivAt.sub_const c).fderiv]

theorem norm_actual_graph_laplace_add_on_true_open
    (f g:SpaceModel→ℝ) (O:Set SpaceModel) (o:IsOpen O) (x:SpaceModel) (hx:x∈O)
    (F:ContDiffOn ℝ 2 f O) (G:ContDiffOn ℝ 2 g O) :
    graphNewtonScalarLaplace (fun z=>f z+g z) x=
      graphNewtonScalarLaplace f x+graphNewtonScalarLaplace g x := by
  have Fd (z:SpaceModel) (hz:z∈O) : DifferentiableAt ℝ f z :=
    (F.contDiffAt (o.mem_nhds hz)).differentiableAt (by norm_num)
  have Gd (z:SpaceModel) (hz:z∈O) : DifferentiableAt ℝ g z :=
    (G.contDiffAt (o.mem_nhds hz)).differentiableAt (by norm_num)
  have Dd (u:SpaceModel→ℝ) (U:ContDiffOn ℝ 2 u O) (v:SpaceModel) :
      DifferentiableAt ℝ (graphDir v u) x := by
    have E : ContDiffAt ℝ 1 (fderiv ℝ u) x :=
      (U.contDiffAt (o.mem_nhds hx)).fderiv_right (m:=1) (by norm_num)
    exact (E.clm_apply contDiffAt_const).differentiableAt one_ne_zero
  unfold graphNewtonScalarLaplace
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let a := endUnitAxis i
  have E : graphDir a (fun z=>f z+g z)=ᶠ[𝓝 x] fun z=>graphDir a f z+graphDir a g z :=
    (show ∀ᶠz in 𝓝 x,z∈O from o.mem_nhds hx).mono (fun z hz=>norm_actual_graph_dir_add_at f g z a (Fd z hz) (Gd z hz))
  change graphDir a (graphDir a (fun z=>f z+g z)) x=
    graphDir a (graphDir a f) x+graphDir a (graphDir a g) x
  unfold graphDir at *
  rw [E.fderiv_eq]
  exact norm_actual_graph_dir_add_at _ _ x a (Dd f F a) (Dd g G a)

theorem norm_actual_graph_laplace_sub_const_on_true_open
    (f:SpaceModel→ℝ) (c:ℝ) (O:Set SpaceModel) (o:IsOpen O) (x:SpaceModel) (hx:x∈O)
    (F:ContDiffOn ℝ 2 f O) :
    graphNewtonScalarLaplace (fun z=>f z-c) x=graphNewtonScalarLaplace f x := by
  unfold graphNewtonScalarLaplace
  apply Finset.sum_congr rfl
  intro i _
  have E : graphDir (endUnitAxis i) (fun z=>f z-c)=ᶠ[𝓝 x] graphDir (endUnitAxis i) f :=
    (show ∀ᶠz in 𝓝 x,z∈O from o.mem_nhds hx).mono (fun z hz=>norm_actual_graph_dir_sub_const_at f c z _
      ((F.contDiffAt (o.mem_nhds hz)).differentiableAt (by norm_num)))
  unfold graphDir at *
  rw [E.fderiv_eq]

end
end EMClassification
#print axioms EMClassification.norm_actual_graph_laplace_add_on_true_open
#print axioms EMClassification.norm_actual_graph_laplace_sub_const_on_true_open
