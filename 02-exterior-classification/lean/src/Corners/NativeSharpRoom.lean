import C30RSeat03CornerProject
import C30RSeat03JointFamily
open Set Filter Function Metric Matrix
open scoped BigOperators Topology Matrix ContDiff
namespace EMClassification.Tod4
open Tod3.StationaryTransform
noncomputable section

def c30rNativeEndSharp (G:C30RCornerCoord→R4)(K:C30RCornerCoord→V4)(f:C30RCornerCoord→ℝ)
    (u v t:C30RCornerCoord→ℝ)(s:ℝ)(z:C30RCornerCoord):R4:=
  fun i j=>c30rEndSharpFactor s (f z) (u z) (v z) (t z)*
    (G z i j-(sharpC (c30rEndSharpEll s) (f z)/(sharpQ (c30rEndSharpEll s) (f z))^2)*(K z i*K z j))

def c30rNativeEndSharpRoom (O:Set C30RCornerCoord)
    (G:C30RCornerCoord→R4)(K:C30RCornerCoord→V4)(f₀:C30RCornerCoord→ℝ)(u v t:C30RCornerCoord→ℝ):Set C30RJointDomain:=
  {w | w.2∈O ∧ 0<1+w.1 ∧ 0<sharpQ (c30rEndSharpEll w.1) (f₀ w.2) ∧
    0<c30rEndSharpD w.1 (f₀ w.2) (u w.2) (v w.2) (t w.2)}

/-- Smoothness for the joint true family is derived BEFORE taking compact
sets of parameters. Neither the reciprocal q, D, graph symbol nor the
curvature of the transformed metric is an independent datum. -/
theorem c30r_native_covariant_field_and_true_Killing_square_jointly_generate_the_open_smooth_family
    (O:Set C30RCornerCoord) (o:IsOpen O) (G:C30RCornerCoord→R4)(K:C30RCornerCoord→V4)(f₀:C30RCornerCoord→ℝ)
    (u v t:C30RCornerCoord→ℝ)
    (gs:∀i j,ContDiffOn ℝ ∞ (fun x=>G x i j) O)
    (vs:∀i,ContDiffOn ℝ ∞ (fun x=>K x i) O)(fₛ:ContDiffOn ℝ ∞ f₀ O)
    (us:ContDiffOn ℝ ∞ u O)(bs:ContDiffOn ℝ ∞ v O)(ts:ContDiffOn ℝ ∞ t O) :
    let R:=c30rNativeEndSharpRoom O G K f₀ u v t
    IsOpen R ∧ ∀i j,ContDiffOn ℝ ∞ (fun w:C30RJointDomain=>c30rNativeEndSharp G K f₀ u v t w.1 w.2 i j) R:=by
  intro R
  let E:Set C30RJointDomain:={w | w.2∈O ∧ 0<1+w.1}
  have eo:IsOpen E:=(o.preimage continuous_snd).inter (isOpen_lt continuous_const (continuous_const.add continuous_fst))
  let f:=fun w:C30RJointDomain=>f₀ w.2
  let ξ:=fun w:C30RJointDomain=>K w.2
  let q:=fun w:C30RJointDomain=>sharpQ (c30rEndSharpEll w.1) (f w)
  let D:=fun w:C30RJointDomain=>c30rEndSharpD w.1 (f w) (u w.2) (v w.2) (t w.2)
  have g (i j):ContDiffOn ℝ ∞ (fun w:C30RJointDomain=>G w.2 i j) E:=(gs i j).comp contDiff_snd.contDiffOn (fun _ m=>m.1)
  have xs (i):ContDiffOn ℝ ∞ (fun w:C30RJointDomain=>ξ w i) E:=(vs i).comp contDiff_snd.contDiffOn (fun _ m=>m.1)
  have fs:ContDiffOn ℝ ∞ f E:=fₛ.comp contDiff_snd.contDiffOn (fun _ m=>m.1)
  have ell:ContDiffOn ℝ ∞ (fun w:C30RJointDomain=>c30rEndSharpEll w.1) E:=
    (contDiffOn_const.sub contDiff_fst.contDiffOn).div (contDiffOn_const.add contDiff_fst.contDiffOn)
      (fun w mw=>(show 0<1+w.1 from mw.2).ne')
  have qs:ContDiffOn ℝ ∞ q E:=contDiffOn_const.sub (ell.mul fs)
  have field (a:C30RCornerCoord→ℝ)(h:ContDiffOn ℝ ∞ a O):ContDiffOn ℝ ∞ (fun w:C30RJointDomain=>a w.2) E:=
    h.comp contDiff_snd.contDiffOn (fun _ m=>m.1)
  have ds:ContDiffOn ℝ ∞ D E:=
    ((contDiff_fst.contDiffOn.add ((contDiffOn_const.sub contDiff_fst.contDiffOn).mul
      ((((contDiffOn_const.sub fs).add ((field u us).pow 2)).add ((field v bs).pow 2)).div_const 2))).pow 2).add
      (((contDiffOn_const.sub contDiff_fst.contDiffOn).mul ((field t ts).div_const 2)).pow 2)
  have re:R⊆E:=fun w h=>⟨h.1,h.2.1⟩
  have ro:IsOpen R:=by
    rw [isOpen_iff_mem_nhds];intro w hw
    have we:=eo.mem_nhds (re hw)
    filter_upwards [we,(qs.continuousOn.continuousAt we).eventually (lt_mem_nhds (show 0<q w from hw.2.2.1)),
      (ds.continuousOn.continuousAt we).eventually (lt_mem_nhds (show 0<D w from hw.2.2.2))] with z h hz hD
    exact ⟨h.1,h.2,hz,hD⟩
  have q0(w)(m:w∈R):q w≠0:=ne_of_gt m.2.2.1
  have dpos(w)(m:w∈R):0<D w/q w:=div_pos m.2.2.2 m.2.2.1
  have dvs:ContDiffOn ℝ ∞ (fun w=>D w/q w) R:=(ds.mono re).div (qs.mono re) q0
  have rpow:ContDiffOn ℝ ∞ (fun w=>(D w/q w)^(-(2/3):ℝ)) R:=by
    apply (((dvs.log (fun w m=>(dpos w m).ne')).mul (contDiffOn_const (c:=(-(2/3):ℝ)))).exp).congr
    intro w mw;exact Real.rpow_def_of_pos (dpos w mw) _
  have A:ContDiffOn ℝ ∞ (fun w=>c30rEndSharpFactor w.1 (f w) (u w.2) (v w.2) (t w.2)) R:=(ds.mono re).mul rpow
  have c:ContDiffOn ℝ ∞ (fun w=>sharpC (c30rEndSharpEll w.1) (f w)) E:=ell.mul (contDiffOn_const.sub (ell.mul fs))
  have coef:ContDiffOn ℝ ∞ (fun w=>sharpC (c30rEndSharpEll w.1) (f w)/(q w)^2) R:=
    (c.mono re).div ((qs.mono re).pow 2) (fun w m=>pow_ne_zero _ (q0 w m))
  refine ⟨ro,?_⟩;intro i j
  exact A.mul (((g i j).mono re).sub (coef.mul (((xs i).mono re).mul ((xs j).mono re))))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_native_covariant_field_and_true_Killing_square_jointly_generate_the_open_smooth_family
