import C30RTod5ARealPositiveBackgroundCoefficientRetainsItsPureJetsAndItsFixedPhysicalLogWeightsR2
import integration_tod3.PairedFluxActualStrongOuterMaxwellPrice

namespace EMClassification.Tod4
open Set Filter Function Metric
open Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux Tod3.PairedGeometry EMClassification.PairedFlux
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
local notation "E" => SpaceModel

def c30rTod5OriginalPowerLogWeight (j:ℕ)(x:E):ℝ:=actualOuterLogWeight x^j
def C30RTod5TrueWeightedScalar (S:ℝ)(k j:ℕ)(f:E→ℝ):Prop:=
  ContDiffOn ℝ ∞ f (restActualExteriorOpen S) ∧
    actualOuterAllCartesianWeightedRates f k (c30rTod5OriginalPowerLogWeight j)
def C30RTod5TrueWeightedVector (S:ℝ)(k j:ℕ)(f:E→V3):Prop:=
  ∀i:Ix3,C30RTod5TrueWeightedScalar S k j (fun x=>f x i)

namespace C30RTod5TrueWeightedScalar

theorem const (S c:ℝ):C30RTod5TrueWeightedScalar S 0 0 (fun _=>c):=by
  refine ⟨contDiffOn_const,?_⟩
  rw [show c30rTod5OriginalPowerLogWeight 0=actualOuterPureWeight from
    funext (fun x=>pow_zero (actualOuterLogWeight x))]
  exact actualOuter_same_constant_has_pure_order_zero c

theorem add {S:ℝ}{k j:ℕ}{f g:E→ℝ}
    (h:C30RTod5TrueWeightedScalar S k j f)(q:C30RTod5TrueWeightedScalar S k j g):
    C30RTod5TrueWeightedScalar S k j (fun x=>f x+g x):=
  ⟨h.1.add q.1,actualOuter_same_weighted_word_rate_add_on_end S f g k _ h.1 q.1 h.2 q.2⟩

theorem mul {S:ℝ}{k l i j:ℕ}{f g:E→ℝ}
    (a:C30RTod5TrueWeightedScalar S k i f)(b:C30RTod5TrueWeightedScalar S l j g):
    C30RTod5TrueWeightedScalar S (k+l) (i+j) (fun x=>f x*g x):=by
  refine ⟨a.1.mul b.1,?_⟩
  have eq:c30rTod5OriginalPowerLogWeight (i+j)=
      (fun x=>c30rTod5OriginalPowerLogWeight i x*c30rTod5OriginalPowerLogWeight j x):=by
    funext x
    change actualOuterLogWeight x^(i+j)=actualOuterLogWeight x^i*actualOuterLogWeight x^j
    exact pow_add _ _ _
  rw [eq]
  exact actualOuter_same_all_cartesian_weighted_rates_multiply S f g k l _ _ a.1 b.1 a.2 b.2

theorem scale {S:ℝ}{k j:ℕ}{f:E→ℝ}(a:C30RTod5TrueWeightedScalar S k j f)(t:ℝ):
    C30RTod5TrueWeightedScalar S k j (fun x=>t*f x):=by
  simpa only [zero_add] using (const S t).mul a

theorem sub {S:ℝ}{k j:ℕ}{f g:E→ℝ}
    (h:C30RTod5TrueWeightedScalar S k j f)(q:C30RTod5TrueWeightedScalar S k j g):
    C30RTod5TrueWeightedScalar S k j (fun x=>f x-g x):=by
  simpa only [neg_mul,one_mul,sub_eq_add_neg] using h.add (q.scale (-1))

theorem congr {S:ℝ}{k j:ℕ}{f g:E→ℝ}(h:C30RTod5TrueWeightedScalar S k j f)
    (e:EqOn f g (restActualExteriorOpen S)):C30RTod5TrueWeightedScalar S k j g:=
  ⟨h.1.congr (fun x hx=>(e hx).symm),actualOuter_same_weighted_word_rate_congr_on_end S f g k _ e h.2⟩

theorem weaken {S:ℝ}{k l i j:ℕ}{f:E→ℝ}
    (h:C30RTod5TrueWeightedScalar S l i f)(kl:k≤l)(ij:i≤j):
    C30RTod5TrueWeightedScalar S k j f:=by
  have nn(x:E)(hx:1≤‖x‖):0≤actualOuterLogWeight x:=
    zero_le_one.trans (le_add_of_nonneg_right (Real.log_nonneg hx))
  have L(x:E)(hx:1≤‖x‖):1≤actualOuterLogWeight x:=le_add_of_nonneg_right (Real.log_nonneg hx)
  exact ⟨h.1,c30rTod5_the_true_weighted_word_limit_can_change_to_a_larger_fixed_native_weight f _ _ k
    (c30rTod5_the_same_native_weight_can_weaken_its_independent_radial_order f _ k l kl h.2
      (fun x hx=>pow_nonneg (nn x hx) _))
    (fun x hx=>pow_le_pow_right₀ (L x hx) ij)⟩

theorem trade {S:ℝ}{k j:ℕ}{f:E→ℝ}(h:C30RTod5TrueWeightedScalar S (k+1) (j+1) f):
    C30RTod5TrueWeightedScalar S k j f:=by
  refine ⟨h.1,?_⟩
  intro I
  obtain ⟨T,T1,C,C0,h⟩:=h.2 I
  refine ⟨T,T1,C,C0,fun x hx=>(h x hx).trans ?_⟩
  have r0:0<‖x‖:=zero_lt_one.trans (T1.trans_lt hx)
  have l0:0≤actualOuterLogWeight x:=zero_le_one.trans
    (le_add_of_nonneg_right (Real.log_nonneg (T1.trans hx.le)))
  have b:actualOuterLogWeight x≤‖x‖:=by
    change 1+Real.log ‖x‖≤‖x‖
    linarith only [Real.log_le_sub_one_of_pos r0]
  change C*(actualOuterLogWeight x^(j+1))/‖x‖^(I.length+(k+1))≤_
  rw [pow_succ]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (pow_nonneg l0 _)) C0)
    (pow_nonneg r0.le _)).trans_eq ?_
  change C*(actualOuterLogWeight x^j*‖x‖)/‖x‖^(I.length+(k+1))=
    C*actualOuterLogWeight x^j/‖x‖^(I.length+k)
  rw [show I.length+(k+1)=I.length+k+1 by omega,pow_succ]
  field_simp [r0.ne']

end C30RTod5TrueWeightedScalar

namespace C30RTod5TrueWeightedVector
theorem add {S:ℝ}{k j:ℕ}{f g:E→V3}
    (h:C30RTod5TrueWeightedVector S k j f)(q:C30RTod5TrueWeightedVector S k j g):
    C30RTod5TrueWeightedVector S k j (fun x=>f x+g x):=fun i=>(h i).add (q i)

theorem sub {S:ℝ}{k j:ℕ}{f g:E→V3}
    (h:C30RTod5TrueWeightedVector S k j f)(q:C30RTod5TrueWeightedVector S k j g):
    C30RTod5TrueWeightedVector S k j (fun x=>f x-g x):=fun i=>(h i).sub (q i)

theorem smul {S:ℝ}{k l i j:ℕ}{a:E→ℝ}{b:E→V3}
    (aS:C30RTod5TrueWeightedScalar S k i a)(bS:C30RTod5TrueWeightedVector S l j b):
    C30RTod5TrueWeightedVector S (k+l) (i+j) (fun x=>a x • b x):=fun k=>aS.mul (bS k)

theorem cross {S:ℝ}{k l i j:ℕ}{a b:E→V3}
    (aS:C30RTod5TrueWeightedVector S k i a)(bS:C30RTod5TrueWeightedVector S l j b):
    C30RTod5TrueWeightedVector S (k+l) (i+j) (fun x=>cross3 (a x) (b x)):=by
  intro t
  fin_cases t
  · simpa [cross3] using ((aS 1).mul (bS 2)).sub ((aS 2).mul (bS 1))
  · simpa [cross3] using ((aS 2).mul (bS 0)).sub ((aS 0).mul (bS 2))
  · simpa [cross3] using ((aS 0).mul (bS 1)).sub ((aS 1).mul (bS 0))

theorem dot {S:ℝ}{k l i j:ℕ}{a b:E→V3}
    (aS:C30RTod5TrueWeightedVector S k i a)(bS:C30RTod5TrueWeightedVector S l j b):
    C30RTod5TrueWeightedScalar S (k+l) (i+j) (fun x=>dot3 (a x) (b x)):=by
  simpa only [dot3,Fin.sum_univ_three,add_assoc] using
    (((aS 0).mul (bS 0)).add ((aS 1).mul (bS 1))).add ((aS 2).mul (bS 2))
end C30RTod5TrueWeightedVector

#print axioms C30RTod5TrueWeightedScalar.mul
#print axioms C30RTod5TrueWeightedScalar.trade
#print axioms C30RTod5TrueWeightedVector.cross
#print axioms C30RTod5TrueWeightedVector.dot
end
end EMClassification.Tod4
