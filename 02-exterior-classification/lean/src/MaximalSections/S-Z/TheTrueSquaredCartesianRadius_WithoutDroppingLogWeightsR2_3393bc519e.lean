import TOD4_GRAPH_ACTUAL_REST_CARTESIAN_WEIGHTED_CONSTANT_AND_POWER_TRADE_R4
import C30RTod5TheSameActualAffineAnnularWordsReturnEveryPhysicalFrechetRateWithoutChangingTheHeightOrItsPoleR2

namespace EMClassification.Tod4
open Set Function Metric Filter
open Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel

private theorem c30rTod5_original_coordinate_columns_have_their_exact_radius_weight (i:Ix3):
    actualOuterAllCartesianWeightedRates (fun x:V=>x i) 0 (fun x=>‖x‖):=by
  let p:V→L[ℝ]ℝ:=EuclideanSpace.proj i
  have first(j:Ix3):restTrueCartesianIterated [j] (fun x:V=>x i)=(fun _=>p (endUnitAxis j)):=by
    funext x
    change fderiv ℝ (fun z=>p z) x (endUnitAxis j)=_
    rw [p.hasFDerivAt.fderiv]
  have constWord(j:Ix3)(J:List Ix3):∃a:ℝ,
      restTrueCartesianIterated (j::J) (fun x:V=>x i)=(fun _=>a):=by
    induction J generalizing j with
    | nil=>exact ⟨_,first j⟩
    | cons k J ih=>
      obtain ⟨a,he⟩:=ih k
      refine ⟨0,?_⟩
      funext x
      change fderiv ℝ (restTrueCartesianIterated (k::J) (fun x:V=>x i)) x (endUnitAxis j)=0
      rw [he]
      simp
  intro I
  refine ⟨1,le_rfl,1,zero_le_one,fun x hx=>?_⟩
  have rp:0<‖x‖:=zero_lt_one.trans hx
  cases I with
  | nil=>
    simp only [restTrueCartesianIterated,List.length_nil,zero_add,pow_zero,div_one,one_mul]
    exact PiLp.norm_apply_le x i
  | cons j J=>
    cases J with
    | nil=>
      rw [first j]
      have ax:‖endUnitAxis j‖=1:=by
        rw [endUnitAxis_basis]
        exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one j
      have ub:|p (endUnitAxis j)|≤1:=by
        change ‖(endUnitAxis j) i‖≤1
        exact (PiLp.norm_apply_le (endUnitAxis j) i).trans_eq ax
      simpa only [List.length_cons,List.length_nil,zero_add,Nat.zero_add,Nat.add_zero,one_mul,pow_one,
        div_self rp.ne'] using ub
    | cons k J=>
      obtain ⟨a,h⟩:=constWord k J
      have z:restTrueCartesianIterated (j::k::J) (fun x:V=>x i) x=0:=by
        change fderiv ℝ (restTrueCartesianIterated (k::J) (fun x:V=>x i)) x (endUnitAxis j)=0
        rw [h]
        simp
      rw [z,abs_zero]
      positivity

theorem c30rTod5_the_original_squared_cartesian_radius_has_its_exact_true_quadratic_word_weight :
    actualOuterAllCartesianWeightedRates (fun x:V=>‖x‖^2) 0 (fun x=>‖x‖^2):=by
  let f:=fun (i:Ix3)(x:V)=>x i*x i
  have sm(i:Ix3):ContDiff ℝ ∞ (fun x:V=>x i):=by
    let L:V→L[ℝ]ℝ:=EuclideanSpace.proj i
    exact L.contDiff
  have h(i:Ix3):actualOuterAllCartesianWeightedRates (f i) 0 (fun x=>‖x‖^2):=by
    simpa only [pow_two,zero_add] using actualOuter_same_all_cartesian_weighted_rates_multiply
      1 (fun x:V=>x i) (fun x:V=>x i) 0 0 (fun x=>‖x‖) (fun x=>‖x‖)
      (sm i).contDiffOn (sm i).contDiffOn
      (c30rTod5_original_coordinate_columns_have_their_exact_radius_weight i)
      (c30rTod5_original_coordinate_columns_have_their_exact_radius_weight i)
  have just:actualOuterAllCartesianWeightedRates (fun x=>∑i:Ix3,f i x) 0 (fun x=>‖x‖^2):=
    actualOuter_same_weighted_word_rate_finite_sum_on_end 1 Finset.univ f 0 _ 
      (fun i _=>((sm i).mul (sm i)).contDiffOn) (fun i _=>h i)
  exact actualOuter_same_weighted_word_rate_congr_on_end 1 _ _ 0 _
    (fun x _=>by simpa only [f,pow_two] using (EuclideanSpace.real_norm_sq_eq x).symm) just

theorem c30rTod5_the_literal_squared_radius_removes_two_graded_orders_without_losing_the_true_cartesian_weight
    (f W:V→ℝ)(R:ℝ)(k:ℕ)
    (fs:ContDiffOn ℝ ∞ f (restActualExteriorOpen R))
    (fa:actualOuterAllCartesianWeightedRates f (k+2) W):
    actualOuterAllCartesianWeightedRates (fun x=>‖x‖^2*f x) k W:=by
  have smooth:ContDiff ℝ ∞ (fun x:V=>‖x‖^2):=by
    have h: (fun x:V=>‖x‖^2)=(fun x=>∑i:Ix3,(x i)^2):=funext EuclideanSpace.real_norm_sq_eq
    rw [h]
    refine contDiffOn_univ.mp (ContDiffOn.sum (fun i _=>?_))
    let L:V→L[ℝ]ℝ:=EuclideanSpace.proj i
    exact (L.contDiff.pow 2).contDiffOn
  have both:=actualOuter_same_all_cartesian_weighted_rates_multiply R (fun x:V=>‖x‖^2) f 0 (k+2)
    (fun x=>‖x‖^2) W smooth.contDiffOn fs c30rTod5_the_original_squared_cartesian_radius_has_its_exact_true_quadratic_word_weight fa
  simp only [zero_add] at both
  intro I
  obtain ⟨T,T1,A,A0,hA⟩:=both I
  refine ⟨T,T1,A,A0,fun x hx=>(hA x hx).trans_eq ?_⟩
  have rp:0<‖x‖:=zero_lt_one.trans (T1.trans_lt hx)
  change A*(‖x‖^2*W x)/‖x‖^(I.length+(k+2))=A*W x/‖x‖^(I.length+k)
  rw [show I.length+(k+2)=I.length+k+2 by omega,pow_add]
  field_simp [rp.ne']

#print axioms c30rTod5_the_original_squared_cartesian_radius_has_its_exact_true_quadratic_word_weight
#print axioms c30rTod5_the_literal_squared_radius_removes_two_graded_orders_without_losing_the_true_cartesian_weight
end
end EMClassification.Tod4
