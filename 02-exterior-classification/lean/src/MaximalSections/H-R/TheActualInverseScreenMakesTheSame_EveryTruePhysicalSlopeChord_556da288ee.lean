import C30RTod5TheBoundedActualExtremeMetricAndInverseWithTheirOwnPressureMarginLiveInOneCompactOriginalConormalPriceBook

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "M4" => Matrix Ix4 Ix4 ℝ

/-- The physical jet \((x,t,Dw)\) has a varying event, but after
comparison at a fixed actual event its own Lorentz inverse screen
makes the pressure concave on the complete measured slope chord.
The lower order source and angle bounds need not be used here. -/
theorem c30rTod5_the_true_inverse_spatial_screen_pays_its_own_exact_concave_pressure_interpolation_for_all_tilted_slopes
    (A:M4)(u v:V)(t:ℝ)(tp:0≤t)(t1:t≤1)
    (S:∀x:V,0≤∑i:Ix3,∑j:Ix3,A i.succ j.succ*x i*x j):
    t*c30rTod5SameInverseMatrixSlopeSquare A u+(1-t)*c30rTod5SameInverseMatrixSlopeSquare A v
      ≤c30rTod5SameInverseMatrixSlopeSquare A (t•u+(1-t)•v):=by
  let P(w:V):ℝ:=∑i:Ix3,A 0 i.succ*w i
  let Q(w:V):ℝ:=∑i:Ix3,∑j:Ix3,A i.succ j.succ*w i*w j
  let w:V:=t•u+(1-t)•v
  have leg(i:Ix3):w i=t*u i+(1-t)*v i:=rfl
  have dif(i:Ix3):(u-v) i=u i-v i:=rfl
  have l:P w=t*P u+(1-t)*P v:=by
    change (∑i:Ix3,A 0 i.succ*w i)=t*(∑i:Ix3,A 0 i.succ*u i)+(1-t)*(∑i:Ix3,A 0 i.succ*v i)
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>by rw [leg];ring)
  have e:Q w+(t*(1-t))*Q (u-v)=t*Q u+(1-t)*Q v:=by
    change (∑i:Ix3,∑j:Ix3,A i.succ j.succ*w i*w j)+
        (t*(1-t))*(∑i:Ix3,∑j:Ix3,A i.succ j.succ*(u-v) i*(u-v) j)=
      t*(∑i:Ix3,∑j:Ix3,A i.succ j.succ*u i*u j)+
        (1-t)*(∑i:Ix3,∑j:Ix3,A i.succ j.succ*v i*v j)
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by
      rw [leg i,leg j,dif i,dif j]
      ring))
  change t*(0-A 0 0+2*P u-Q u)+(1-t)*(0-A 0 0+2*P v-Q v)≤0-A 0 0+2*P w-Q w
  have h:0≤(t*(1-t))*Q (u-v):=mul_nonneg (mul_nonneg tp (sub_nonneg.mpr t1)) (S _)
  rw [l]
  linarith only [e,h]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_inverse_spatial_screen_pays_its_own_exact_concave_pressure_interpolation_for_all_tilted_slopes
