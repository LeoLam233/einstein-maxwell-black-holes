import TOD4_GRAPH_ACTUAL_SMOOTH_VERTICAL_REGRAPH_R2

/-! The implicit graph and the original graph have the same
physical conormal, divided by its positive evaluation on the
chosen future vertical. This is the normalization in C30R §7,
not a new independently prescribed slope field. -/
namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actualGraph_regraph_same_conormal_on_every_real_tangent
    (F : ℝ×E→ℝ) (u : E→ℝ) (x : E)
    (hF : DifferentiableAt ℝ F (u x,x)) (hu : DifferentiableAt ℝ u x)
    (zero : (fun y=>F (u y,y))=ᶠ[𝓝 x] (fun _=>0)) (w : ℝ×E) :
    fderiv ℝ F (u x,x) w =
      fderiv ℝ F (u x,x) (1,0)*(w.1-fderiv ℝ u x w.2) := by
  let d := fderiv ℝ F (u x,x)
  let U := fderiv ℝ u x
  have hd : HasFDerivAt (fun y=>(u y,y)) (U.prod (ContinuousLinearMap.id ℝ E)) x :=
    hu.hasFDerivAt.prodMk (hasFDerivAt_id x)
  let X := fun y=>(u y,y)
  have hX : HasFDerivAt X (U.prod (ContinuousLinearMap.id ℝ E)) x := hd
  have hL : HasFDerivAt F d (X x) := hF.hasFDerivAt
  have hc : HasFDerivAt (F∘X) (d.comp (U.prod (ContinuousLinearMap.id ℝ E))) x :=
    hL.comp x hX
  have D : (fun y=>F (u y,y))=F∘X := rfl
  have j : fderiv ℝ (fun y=>F (u y,y)) x=0 := by
    rw [zero.fderiv_eq]
    have d : fderiv ℝ (fun _ : E=>(0:ℝ))=0 := fderiv_const (0:ℝ)
    exact congrFun d x
  have k : d.comp (U.prod (ContinuousLinearMap.id ℝ E))=0 := by
    rw [D,hc.fderiv] at j
    exact j
  have invisible (v : E) : d (U v,v)=0 := by
    have e := congrArg (fun A : E→L[ℝ]ℝ=>A v) k
    exact e
  have split : w=(w.1-U w.2) • ((1,0):ℝ×E)+(U w.2,w.2) := by
    apply Prod.ext
    · change w.1=(w.1-U w.2)*1+U w.2
      ring
    · change w.2=(w.1-U w.2) • (0:E)+w.2
      rw [smul_zero,zero_add]
  change d w=d (1,0)*(w.1-U w.2)
  calc
    d w=d ((w.1-U w.2) • ((1,0):ℝ×E)+(U w.2,w.2)) := congrArg d split
    _ = d (1,0)*(w.1-U w.2) := by rw [map_add,map_smul,invisible,add_zero,smul_eq_mul,mul_comm]

theorem actualGraph_regraph_real_normalization_of_old_conormal
    (F : ℝ×E→ℝ) (u : E→ℝ) (x : E)
    (hF : DifferentiableAt ℝ F (u x,x)) (hu : DifferentiableAt ℝ u x)
    (zero : (fun y=>F (u y,y))=ᶠ[𝓝 x] (fun _=>0))
    (transverse : 0<fderiv ℝ F (u x,x) (1,0)) (w : ℝ×E) :
    fderiv ℝ F (u x,x) w/fderiv ℝ F (u x,x) (1,0)=w.1-fderiv ℝ u x w.2 := by
  rw [actualGraph_regraph_same_conormal_on_every_real_tangent F u x hF hu zero w,
    mul_div_cancel_left₀ _ transverse.ne']

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_regraph_same_conormal_on_every_real_tangent
#print axioms EMClassification.Tod4.actualGraph_regraph_real_normalization_of_old_conormal