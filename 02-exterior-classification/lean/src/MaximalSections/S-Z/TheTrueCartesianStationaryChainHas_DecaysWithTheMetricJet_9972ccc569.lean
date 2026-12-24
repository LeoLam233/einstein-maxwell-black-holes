import TOD4_GRAPH_ACTUAL_OUTER_SLOPE_HOLDER_JET_COMPOSITION_R2
import Mathlib.Analysis.Normed.Operator.Basic

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel

def c30rTod5CartesianComposedSlopeMatrix {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
    (F:Ix3→X×V→ℝ)(B:V→X)(p:V→V)(x:V):Matrix Ix3 Ix3 ℝ:=
  fun i j=>fderiv ℝ (F i) (B x,p x) (0,endUnitAxis j)

def c30rTod5CartesianComposedHorizontalLoad {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
    (F:Ix3→X×V→ℝ)(B:V→X)(p:V→V)(x:V):ℝ:=
  -(∑i:Ix3,fderiv ℝ (F i) (B x,p x) (fderiv ℝ B x (endUnitAxis i),0))

/-- The fixed-slope horizontal derivative of the full physical
stationary flux is already small in the initial Hölder norm.
The price is linear in the actual spatial metric derivative
and its Lipschitz norm. No derivative of the graph slope
appears in this load or in the proof of its estimate. -/
theorem c30rTod5_the_real_frozen_cartesian_stationary_flux_symbol_is_Holder_and_its_horizontal_load_is_small_using_only_the_same_first_graph_jet
    {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
    (F:Ix3→X×V→ℝ)(B:V→X)(p:V→V)(U:Set V)(K:Set (X×V))
    (α C M E:ℝ)(C0:0≤C)(M0:0≤M)(E0:0≤E)
    (inK:∀x∈U,(B x,p x)∈K)
    (H:∀i:Ix3,ActualGraphLocalScalarHolderBound U α C (fun x=>p x i))
    (d:∀x∈U,∀y∈U,‖x-y‖≤2*‖x-y‖^α)
    (V₀:∀i x,x∈K→‖fderiv ℝ (F i) x‖≤M)
    (V₁:∀i x,x∈K→∀y∈K,‖fderiv ℝ (F i) x-fderiv ℝ (F i) y‖≤M*‖x-y‖)
    (B₀:∀x∈U,‖fderiv ℝ B x‖≤E)
    (B₁:∀x∈U,∀y∈U,‖B x-B y‖≤E*‖x-y‖)
    (B₂:∀x∈U,∀y∈U,‖fderiv ℝ B x-fderiv ℝ B y‖≤E*‖x-y‖):
    (∀i j,ActualGraphLocalScalarHolderBound U α (M*(1+2*E+3*C))
      (fun x=>c30rTod5CartesianComposedSlopeMatrix F B p x i j)) ∧
    ActualGraphLocalScalarHolderBound U α (3*M*E*(3+2*E+3*C))
      (c30rTod5CartesianComposedHorizontalLoad F B p):=by
  let A:=fun (i:Ix3) (x:V)=>fderiv ℝ (F i) (B x,p x)
  let e:=fun i:Ix3=>endUnitAxis i
  have e1 (i:Ix3):‖e i‖=1:=by
    rw [show e i=endUnitAxis i from rfl,endUnitAxis_basis]
    exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one i
  have cov(x:V)(Xx:x∈U)(y:V)(Y:y∈U):
      ‖(B x,p x)-(B y,p y)‖≤(2*E+3*C)*‖x-y‖^α:=by
    have a:‖B x-B y‖≤2*E*‖x-y‖^α:=
      (B₁ x Xx y Y).trans ((mul_le_mul_of_nonneg_left (d x Xx y Y) E0).trans_eq (by ring))
    have b:=actualGraph_same_outer_slope_Holder_in_Euclidean_norm U p α C H x Xx y Y
    change max ‖B x-B y‖ ‖p x-p y‖≤_
    have h:=Real.rpow_nonneg (norm_nonneg (x-y)) α
    exact max_le (a.trans (by nlinarith only [mul_nonneg (show 0≤3*C by positivity) h]))
      (b.trans (by nlinarith only [mul_nonneg (show 0≤2*E by positivity) h]))
  have A0 (i:Ix3)(x:V)(Xx:x∈U):‖A i x‖≤M:=V₀ i _ (inK x Xx)
  have A1 (i:Ix3)(x:V)(Xx:x∈U)(y:V)(Y:y∈U):
      ‖A i x-A i y‖≤(M*(2*E+3*C))*‖x-y‖^α:=
    (V₁ i _ (inK x Xx) _ (inK y Y)).trans
      ((mul_le_mul_of_nonneg_left (cov x Xx y Y) M0).trans_eq (by ring))
  refine ⟨fun i j=>⟨?_,?_⟩,?_⟩
  · intro x Xx
    change |A i x (0,e j)|≤_
    rw [←Real.norm_eq_abs]
    have h:‖((0:X),e j)‖=1:=by change max ‖(0:X)‖ ‖e j‖=1;simp [e1]
    exact ((A i x).le_opNorm _).trans (by rw [h,mul_one];have a:=A0 i x Xx; nlinarith)
  · intro x Xx y Y
    change |A i x (0,e j)-A i y (0,e j)|≤_
    rw [←ContinuousLinearMap.sub_apply,←Real.norm_eq_abs]
    have h:‖((0:X),e j)‖=1:=by change max ‖(0:X)‖ ‖e j‖=1;simp [e1]
    exact ((A i x-A i y).le_opNorm _).trans (by
      rw [h,mul_one]
      have a:=A1 i x Xx y Y
      nlinarith only [a,mul_nonneg M0 (Real.rpow_nonneg (norm_nonneg (x-y)) α)])
  let w:=fun (i:Ix3) (x:V)=>(fderiv ℝ B x (e i),(0:V))
  let f:=fun (i:Ix3) (x:V)=>A i x (w i x)
  have Bm (i:Ix3)(x:V)(Xx:x∈U):‖w i x‖≤E:=by
    have b:‖fderiv ℝ B x (e i)‖≤E:=
      ((fderiv ℝ B x).le_opNorm _).trans (by rw [e1,mul_one];exact B₀ x Xx)
    change max ‖fderiv ℝ B x (e i)‖ ‖(0:V)‖≤E
    exact max_le b (by simpa using E0)
  have Bw (i:Ix3)(x:V)(Xx:x∈U)(y:V)(Y:y∈U):‖w i x-w i y‖≤2*E*‖x-y‖^α:=by
    have b:‖(fderiv ℝ B x-fderiv ℝ B y) (e i)‖≤E*‖x-y‖:=
      ((fderiv ℝ B x-fderiv ℝ B y).le_opNorm _).trans
        (by rw [e1,mul_one];exact B₂ x Xx y Y)
    change max ‖fderiv ℝ B x (e i)-fderiv ℝ B y (e i)‖ ‖(0:V)-0‖≤_
    rw [sub_zero,←ContinuousLinearMap.sub_apply,norm_zero,max_eq_left (norm_nonneg _)]
    exact b.trans ((mul_le_mul_of_nonneg_left (d x Xx y Y) E0).trans_eq (by ring))
  have bound(i:Ix3)(x:V)(Xx:x∈U):|f i x|≤M*E:=by
    rw [←Real.norm_eq_abs]
    exact ((A i x).le_opNorm _).trans (mul_le_mul (A0 i x Xx) (Bm i x Xx) (norm_nonneg _) M0)
  have diff(i:Ix3)(x:V)(Xx:x∈U)(y:V)(Y:y∈U):
      |f i x-f i y|≤(M*E*(2+2*E+3*C))*‖x-y‖^α:=by
    have w₁:‖(A i x-A i y) (w i x)‖≤(M*(2*E+3*C)*‖x-y‖^α)*E:=
      ((A i x-A i y).le_opNorm _).trans
        (mul_le_mul (A1 i x Xx y Y) (Bm i x Xx) (norm_nonneg _)
          (by have s:=Real.rpow_nonneg (norm_nonneg (x-y)) α;positivity))
    have w₂:‖A i y (w i x-w i y)‖≤M*(2*E*‖x-y‖^α):=
      ((A i y).le_opNorm _).trans (mul_le_mul (A0 i y Y) (Bw i x Xx y Y) (norm_nonneg _) M0)
    have ar:f i x-f i y=(A i x-A i y) (w i x)+A i y (w i x-w i y):=by
      unfold f
      rw [ContinuousLinearMap.sub_apply,map_sub]
      ring
    rw [ar,←Real.norm_eq_abs]
    exact (norm_add_le _ _).trans ((add_le_add w₁ w₂).trans_eq (by ring))
  refine ⟨?_,?_⟩
  · intro x Xx
    change |-(∑i:Ix3,f i x)|≤_
    rw [abs_neg]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _=>bound i x Xx)).trans
      (by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
          nlinarith only [mul_nonneg (mul_nonneg M0 E0) (show 0≤2+2*E+3*C by positivity)]))
  · intro x Xx y Y
    change |-(∑i:Ix3,f i x)- -(∑i:Ix3,f i y)|≤_
    rw [show -(∑i:Ix3,f i x)- -(∑i:Ix3,f i y)= -(∑i:Ix3,(f i x-f i y)) by
          rw [Finset.sum_sub_distrib];ring,abs_neg]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _=>diff i x Xx y Y)).trans
      (by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
          nlinarith only [mul_nonneg (mul_nonneg M0 E0) (Real.rpow_nonneg (norm_nonneg (x-y)) α)]))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_real_frozen_cartesian_stationary_flux_symbol_is_Holder_and_its_horizontal_load_is_small_using_only_the_same_first_graph_jet
