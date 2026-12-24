import C30RSeat03SharpCornerTrace
import C30RSeat03AngularFamily
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open Set Matrix
open scoped BigOperators Matrix Topology ContDiff
namespace EMClassification.Tod4
open Tod3.StationaryTransform
noncomputable section

def c30rEndSharpEll (s:ℝ):ℝ:=(1-s)/(1+s)
def c30rEndSharpD (s f u v t:ℝ):ℝ:=(s+(1-s)*((1-f+u^2+v^2)/2))^2+((1-s)*(t/2))^2
def c30rEndSharpFactor (s f u v t:ℝ):ℝ:=
  let D:=c30rEndSharpD s f u v t
  D*(D/sharpQ (c30rEndSharpEll s) f)^(-(2/3):ℝ)

/-- With the actual one-sided electric, magnetic and twist readings, both
denominators are paid on the lip for the *closed* interval including s=0. -/
theorem c30r_nonpositive_native_Killing_norm_on_the_corner_pays_the_closed_family_projective_reserve
    (s f u v t:ℝ) (s0:0≤s) (s1:s≤1) (hf:f≤0) :
    0≤c30rEndSharpEll s ∧ 1≤sharpQ (c30rEndSharpEll s) f ∧
    (1/4:ℝ)≤c30rEndSharpD s f u v t ∧ 0<c30rEndSharpFactor s f u v t := by
  have a:0≤c30rEndSharpEll s:=div_nonneg (sub_nonneg.mpr s1) (by linarith)
  have q:1≤sharpQ (c30rEndSharpEll s) f:=by unfold sharpQ;linarith only [mul_nonpos_of_nonneg_of_nonpos a hf]
  have r:1/2≤(1-f+u^2+v^2)/2:=by nlinarith only [hf,sq_nonneg u,sq_nonneg v]
  have x:1/2≤s+(1-s)*((1-f+u^2+v^2)/2):=by nlinarith only [s0,mul_le_mul_of_nonneg_left r (sub_nonneg.mpr s1)]
  have xx:=mul_self_le_mul_self (by norm_num:0≤(1/2:ℝ)) x
  have d:(1/4:ℝ)≤c30rEndSharpD s f u v t:=by unfold c30rEndSharpD;nlinarith only [xx,sq_nonneg ((1-s)*(t/2))]
  have dq:0<c30rEndSharpD s f u v t:=(by norm_num:(0:ℝ)<1/4).trans_le d
  exact ⟨a,q,d,mul_pos dq (Real.rpow_pos_of_pos (div_pos dq (zero_lt_one.trans_le q)) _)⟩

def c30rParamSharpCorner (G:C30RCornerCoord→R4)(V:C30RCornerCoord→V4)
    (u v t:C30RCornerCoord→ℝ)(s:ℝ)(z:C30RCornerCoord):R4:=
  let f:=sharpNorm (G z) (V z)
  horizontalSharpMetric (G z) (V z) (c30rEndSharpEll s) (c30rEndSharpFactor s f (u z) (v z) (t z))

/-- At each physical zero section on which T is angular, both the scalar
reserve and the new positive screen are deduced from the bare metric and
potentials, also at the endpoint s=0. -/
theorem c30r_the_original_projective_conformal_law_pays_its_own_sharp_normal_factor_and_screen_trace_all_the_way_to_zero
    (G:C30RCornerCoord→R4)(V:C30RCornerCoord→V4)(u v t:C30RCornerCoord→ℝ)
    (s:ℝ)(z:C30RCornerCoord)(C:ℝ)(h:Matrix (Fin 2) (Fin 2) ℝ)(y:Fin 2→ℝ)
    (c:0<C)(hs:h.transpose=h)(h0:0<h 0 0)(hd:0<h.det)
    (g:G z=c30rRindlerCov C 1 1 h)(K:V z=c30rScreenKilling y)(s0:0≤s)(s1:s≤1) :
    let f:=sharpNorm (G z) (V z)
    let ell:=c30rEndSharpEll s
    let q:=sharpQ ell f
    let A:=c30rEndSharpFactor s f (u z) (v z) (t z)
    let m:=c30rSharpScreen h y (sharpC ell f/q^2) A
    1≤q ∧ (1/4:ℝ)≤c30rEndSharpD s f (u z) (v z) (t z) ∧ 0<A*C ∧ 0<m.det ∧
      m.det=(A^2/q^2)*h.det ∧ c30rParamSharpCorner G V u v t s z=c30rRindlerCov (A*C) 1 1 m := by
  intro f ell q A m
  have orig:=c30r_true_four_matrix_deformation_on_a_material_zero_section_changes_only_its_angular_rank_one_part C h y ell A
  have ff:f= -(y ⬝ᵥ h *ᵥ y):=by change sharpNorm (G z) (V z)=_;rw [g,K];exact orig.1
  have b:0≤y ⬝ᵥ h *ᵥ y:= (c30r_bifurcation_sharp_screen_has_exact_determinant_and_directional_price h y 0 1 hs h0 hd le_rfl zero_lt_one).1
  obtain ⟨elp,qp,d,a⟩:=c30r_nonpositive_native_Killing_norm_on_the_corner_pays_the_closed_family_projective_reserve s f (u z) (v z) (t z) s0 s1 (ff ▸ neg_nonpos.mpr b)
  have screen:=c30r_bifurcation_sharp_screen_has_exact_determinant_and_directional_price h y ell A hs h0 hd elp a
  have ident:m=c30rSharpScreen h y (sharpC ell (-(y ⬝ᵥ h *ᵥ y))/(sharpQ ell (-(y ⬝ᵥ h *ᵥ y)))^2) A:=by dsimp only [m,q];rw [ff]
  refine ⟨qp,d,mul_pos a c,ident ▸ screen.2.2.2.2.1,?_,?_⟩
  · rw [ident,screen.2.2.2.1];dsimp only [q];rw [ff]
  · change horizontalSharpMetric (G z) (V z) ell A=_
    rw [g,K,ident];exact orig.2
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_the_original_projective_conformal_law_pays_its_own_sharp_normal_factor_and_screen_trace_all_the_way_to_zero
