import TOD4_GRAPH_ACTUAL_JACOBI_HESSIAN_SPATIAL_R2
import TOD2_NORM_GAUSS_CODAZZI_R2

/-! The true ambient normal vector's second derivative on the
maximal graph. In induced normal coordinates the Weingarten
derivative separates into the divergence-of-k tangent and
the exact +|k|² n normal. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff BigOperators
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actualGraph_pull_nabla_finset
    {I : Type*} (S : Finset I) (G : Cov2) (j : E→SpaceTimeModel)
    (V : I→E→SpaceTimeModel) (x a : E)
    (hV : ∀ i∈S,DifferentiableAt ℝ (V i) x) :
    normCutPullNabla G j (fun y=>∑ i∈S,V i y) x a =
      ∑ i∈S,normCutPullNabla G j (V i) x a := by
  unfold normCutPullNabla
  rw [fderiv_fun_sum hV]
  simp only [_root_.sum_apply,map_sum,Finset.sum_add_distrib]

theorem actualGraph_second_normal_in_original_frame
    (G : Cov2) (j n : E→SpaceTimeModel) (x a : E)
    (z : Ix3→E) (k : Ix3→E→ℝ)
    (hj : ContDiffAt ℝ (1+1) j x) (hk : ∀ i,DifferentiableAt ℝ (k i) x)
    (hW : (fun y=>normCutPullNabla G j n y a) =ᶠ[𝓝 x]
      (fun y=>∑ i : Ix3,k i y • fderiv ℝ j y (z i)))
    (hSplit : ∀ i,immersionSecond G j x a (z i)=k i x • n x) :
    normCutPullNabla G j (fun y=>normCutPullNabla G j n y a) x a =
      (∑ i : Ix3,(fderiv ℝ (k i) x a) • fderiv ℝ j x (z i)) +
      (∑ i : Ix3,(k i x)^2) • n x := by
  let e := fun i (y : E)=>fderiv ℝ j y (z i)
  have de (i : Ix3) : DifferentiableAt ℝ (e i) x :=
    ((hj.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)).clm_apply
      (differentiableAt_const _)
  have hE (i : Ix3) : normCutPullNabla G j (e i) x a=k i x • n x := by
    have m := norm_cut_pull_moving_tangents G j (fun _=>z i) x a hj (differentiableAt_const _)
    have dConst : fderiv ℝ (fun _ : E=>z i) x=0 := (hasFDerivAt_const (𝕜:=ℝ) (z i) x).fderiv
    change normCutPullNabla G j (e i) x a = (fderiv ℝ j x) ((fderiv ℝ (fun _ : E=>z i) x) a)+immersionSecond G j x a (z i) at m
    simpa only [dConst,zero_apply,map_zero,zero_add,hSplit] using m
  have hV (i : Ix3) : normCutPullNabla G j (fun y=>k i y • e i y) x a=
      (fderiv ℝ (k i) x a) • e i x+(k i x)^2 • n x := by
    rw [norm_cut_pull_nabla_smul G j (e i) (k i) x a (de i) (hk i),hE,smul_smul,pow_two]
  rw [norm_cut_pull_nabla_congr G j _ _ x a hW,
    actualGraph_pull_nabla_finset Finset.univ G j (fun i y=>k i y • e i y) x a
      (fun i _=>(hk i).smul (de i))]
  simp_rw [hV]
  rw [Finset.sum_add_distrib,Finset.sum_smul]

theorem actualGraph_laplace_normal_pair_read
    (G : Cov2) (j n : E→SpaceTimeModel) (x : E)
    (z : Ix3→E) (k : Ix3→Ix3→E→ℝ) (V : SpaceTimeModel)
    (hj : ContDiffAt ℝ (1+1) j x) (hk : ∀ i l,DifferentiableAt ℝ (k i l) x)
    (hW : ∀ i,(fun y=>normCutPullNabla G j n y (z i)) =ᶠ[𝓝 x]
      (fun y=>∑ l : Ix3,k i l y • fderiv ℝ j y (z l)))
    (hSplit : ∀ i l,immersionSecond G j x (z i) (z l)=k i l x • n x) :
    let g := chartB G (j x)
    let v := -g (n x) V
    (-(∑ i : Ix3,g (normCutPullNabla G j (fun y=>normCutPullNabla G j n y (z i)) x (z i)) V) =
      v*(∑ i : Ix3,∑ l : Ix3,(k i l x)^2) -
      (∑ i : Ix3,∑ l : Ix3,(fderiv ℝ (k i l) x (z i))*g (fderiv ℝ j x (z l)) V)) := by
  dsimp only
  have H (i : Ix3) := actualGraph_second_normal_in_original_frame G j n x (z i) z (k i)
    hj (hk i) (hW i) (hSplit i)
  simp_rw [H,map_add,map_sum,map_smul,add_apply,_root_.sum_apply,smul_apply,smul_eq_mul]
  rw [Finset.sum_add_distrib,←Finset.sum_mul]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_pull_nabla_finset
#print axioms EMClassification.Tod4.actualGraph_second_normal_in_original_frame
#print axioms EMClassification.Tod4.actualGraph_laplace_normal_pair_read