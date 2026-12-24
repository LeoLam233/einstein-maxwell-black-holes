import TOD4_GRAPH_ACTUAL_ODD_EXTENSION_LIP_R3

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- No boundary differentiability is put into the old finite graph.
The interior gradient bound and the actual linear zero trace suffice
on the closed positive half of a smaller real room. The existing exact
odd reflection estimate then applies without enlarging the constant. -/
theorem c30rTod5_the_original_positive_regular_graphs_slope_and_zero_trace_give_the_same_lipschitz_bound_across_its_reflected_face
    (w:SpaceModel→ℝ)(r R:ℝ)(lt:r<R)(L:NNReal)(S:ℝ)(sp:0≤S)
    (grad:∀x∈ball (0:SpaceModel) R,0<x 0→DifferentiableAt ℝ w x ∧ ‖fderiv ℝ w x‖≤(L:ℝ))
    (tr:∀x∈ball (0:SpaceModel) R,0<x 0→|w x|≤S*x 0)
    (zero:∀x∈closedBall (0:SpaceModel) r,x 0=0→w x=0):
    LipschitzOnWith L (actualGraphOddExtension w) (closedBall (0:SpaceModel) r):=by
  let B:=closedBall (0:SpaceModel) r
  let U:=ball (0:SpaceModel) R∩{x:SpaceModel|0<x 0}
  let e₀:SpaceModel→L[ℝ]ℝ:=PiLp.proj 2 (fun _ : Ix3=>ℝ) 0
  have bU:∀x∈B,0<x 0→x∈U:=fun _ hb hp=>⟨closedBall_subset_ball lt hb,hp⟩
  have Uc:Convex ℝ U:=(convex_ball _ _).inter (convex_halfSpace_gt e₀.toLinearMap.isLinear 0)
  have interiorPrice {x y:SpaceModel}(hx:x∈U)(hy:y∈U):
      dist (w x) (w y)≤(L:ℝ)*dist x y:=by
    have h:=Uc.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx=>(grad x hx.1 hx.2).1) (fun x hx=>(grad x hx.1 hx.2).2) hy hx
    simpa only [dist_eq_norm] using h
  have limiting {x y:SpaceModel}(hx:x∈B)(hy:y∈B)(xz:x 0=0)(yp:0<y 0):
      dist (w x) (w y)≤(L:ℝ)*dist x y:=by
    by_contra! h
    let Δ:=dist (w x) (w y)-(L:ℝ)*dist x y
    have Δp:0<Δ:=sub_pos.mpr h
    let A:=S*y 0+1
    have U₀:0≤S*y 0:=mul_nonneg sp yp.le
    have ap:0<A:=by dsimp only [A];linarith only [U₀]
    let t:=min (1/2:ℝ) (Δ/(2*A))
    have tp:0<t:=lt_min (by norm_num) (div_pos Δp (by positivity))
    have t1:t≤1:=(min_le_left _ _).trans (by norm_num)
    let z:SpaceModel:=(1-t) • x+t • y
    have zz:z∈B:=(convex_closedBall _ _) hx hy (sub_nonneg.mpr t1) tp.le (by ring)
    have zn:z 0=t*y 0:=by change (1-t)*x 0+t*y 0=_;rw [xz,mul_zero,zero_add]
    have zp:0<z 0:=by rw [zn];exact mul_pos tp yp
    have distance:dist z y=(1-t)*dist x y:=by
      have line:z-y=(1-t) • (x-y):=by dsimp only [z];module
      rw [dist_eq_norm,dist_eq_norm,line,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr t1)]
    have I:=interiorPrice (bU z zz zp) (bU y hy yp)
    have T:=tr z (closedBall_subset_ball lt zz) zp
    have T₁:dist (w x) (w z)=|w z|:=by rw [zero x hx xz,Real.dist_eq,zero_sub,abs_neg]
    have T₂:S*z 0≤t*A:=by
      rw [zn]
      calc
        S*(t*y 0)=t*(S*y 0):=by ring
        _≤t*A:=mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) tp.le
    have ta: t*A≤Δ/2:=by
      have le:=min_le_right (1/2:ℝ) (Δ/(2*A))
      have h₂:0<2*A:=by positivity
      have e: t*(2*A)≤Δ:=(le_div_iff₀ h₂).mp le
      linarith only [show t*(2*A)=2*(t*A) by ring,e]
    have dzy:dist z y≤dist x y:=by
      rw [distance]
      exact mul_le_of_le_one_left dist_nonneg (sub_le_self _ tp.le)
    have out:dist (w x) (w y)≤Δ/2+(L:ℝ)*dist x y:=calc
      _≤dist (w x) (w z)+dist (w z) (w y):=dist_triangle _ _ _
      _≤_:=add_le_add (T₁.trans_le (T.trans (T₂.trans ta))) (I.trans (mul_le_mul_of_nonneg_left dzy L.2))
    dsimp only [Δ] at Δp out
    linarith only [Δp,out]
  apply actualGraph_true_oddExtension_lipschitzOn w r L _ zero
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have X:0≤x 0:=hx.2
  have Y:0≤y 0:=hy.2
  rcases eq_or_lt_of_le X with h|h
  · rcases eq_or_lt_of_le Y with g|g
    · rw [zero x hx.1 h.symm,zero y hy.1 g.symm,dist_self]
      exact mul_nonneg L.2 dist_nonneg
    · exact limiting hx.1 hy.1 h.symm g
  · rcases eq_or_lt_of_le Y with g|g
    · simpa only [dist_comm] using limiting hy.1 hx.1 g.symm h
    · exact interiorPrice (bU _ hx.1 h) (bU _ hy.1 g)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_positive_regular_graphs_slope_and_zero_trace_give_the_same_lipschitz_bound_across_its_reflected_face
