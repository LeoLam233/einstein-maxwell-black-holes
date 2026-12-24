import C30RTod5TheCertifiedStrongMinimumForOneSameSmoothDivergenceWithPhysicalDriftUsesOnlyItsOwnLocalEquation
import C30RTod5TheActualCompactAdjointWeakIdentityIsTheSameDistributionalIntegralOfTheTrueAngularDivergenceR2
import C30RTod5TheRealProductAngularRoomSuppliesItsOwnActualEuclideanKillingAreaChartWithTheSameFourMetricSlotsR4

namespace EMClassification.Tod4
open Tod3.Recovery Set Filter Function Topology Metric
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E₂" => LabelPlane
local notation "∂₀" => c30rTod5EuclideanAngularDerivative

private def angularAuxDrop:SpaceModel→L[ℝ]E₂:=
  c30rTod5WriteSameProductAngle.comp
    ((PiLp.proj 2 (fun _:Fin 3=>ℝ) 1).prod (PiLp.proj 2 (fun _:Fin 3=>ℝ) 2))

private def angularAuxLift:E₂→L[ℝ]SpaceModel:=
  (PiLp.proj 2 (fun _:Fin 2=>ℝ) 0).smulRight (horizonWrittenBasis 1)+
  (PiLp.proj 2 (fun _:Fin 2=>ℝ) 1).smulRight (horizonWrittenBasis 2)

private theorem angularAuxDropBasisZero:angularAuxDrop (horizonWrittenBasis 0)=0:=by
  simp [angularAuxDrop,horizonWrittenBasis,EuclideanSpace.basisFun_apply,PiLp.single_apply,c30rTod5WriteSameProductAngle]

private theorem angularAuxDropBasisSucc (i:Fin 2):
    angularAuxDrop (horizonWrittenBasis i.succ)=knActualAngularAxis i:=by
  fin_cases i <;> simp [angularAuxDrop,horizonWrittenBasis,EuclideanSpace.basisFun_apply,
    c30rTod5WriteSameProductAngle,PiLp.single_apply,Fin.succ]

private theorem angularAuxDropLift (z:E₂):angularAuxDrop (angularAuxLift z)=z:=by
  have P:angularAuxDrop (angularAuxLift z)=c30rTod5WriteSameProductAngle (z 0,z 1):=by
    unfold angularAuxLift
    rw [ContinuousLinearMap.add_apply,map_add,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smulRight_apply,
      map_smul,map_smul,show (1:Fin 3)=(0:Fin 2).succ by decide,show (2:Fin 3)=(1:Fin 2).succ by decide,
      angularAuxDropBasisSucc,angularAuxDropBasisSucc]
    rfl
  exact P.trans (c30rTod5_write_read_same_product_angle z)

/-- Padding the true two-dimensional analytic test problem by a constant
auxiliary variable reuses the certified strong minimum. The true scalar
has the same values, the normal derivative is zero, and the identity
coefficient in the dummy direction adds no term to its equation. -/
theorem c30rTod5_a_true_nonnegative_two_dimensional_angular_density_reaching_zero_vanishes_in_its_own_germ
    (O:Set E₂)(oo:IsOpen O)(z:E₂)(Z:z∈O)
    (a:Fin 2→Fin 2→E₂→ℝ)(b:Fin 2→E₂→ℝ)(u:E₂→ℝ)
    (as:∀i j,ContDiffOn ℝ ∞ (a i j) O)(bs:∀i,ContDiffOn ℝ ∞ (b i) O)
    (us:ContDiffOn ℝ ∞ u O)(up:∀x∈O,0≤u x)(u0:u z=0)
    (c:ℝ)(cp:0<c)(c₁:c≤1)
    (ell:∀ x∈O,∀v:Fin 2→ℝ,c*(∑i,v i^2)≤∑i,∑j,a i j x*v i*v j)
    (pde:∀x∈O,c30rTod5ActualAngularNativeDivergenceOperator a b u x=0):
    u=ᶠ[𝓝 z]0 := by
  classical
  let P:=angularAuxDrop
  let Q:SpaceModel→E₂:=fun x=>z+P x
  have Q0:Q 0=z:=by simp [Q]
  have Qs:ContDiff ℝ ∞ Q:=contDiff_const.add P.contDiff
  obtain ⟨r,rp,rest⟩:=Metric.isOpen_iff.1 (oo.preimage Qs.continuous) 0 (by rwa [mem_preimage,Q0])
  let U:=ball (0:SpaceModel) r
  have Uo:IsOpen U:=isOpen_ball
  have QU:MapsTo Q U O:=fun x X=>rest X
  let A(x:SpaceModel)(i j:Fin 3):ℝ:=
    Fin.cases (Fin.cases 1 (fun _=>0) j) (fun i=>Fin.cases 0 (fun j=>a i j (Q x)) j) i
  let B(x:SpaceModel)(i:Fin 3):ℝ:=Fin.cases 0 (fun i=>b i (Q x)) i
  let v:=u∘Q
  have vS:ContDiffOn ℝ ∞ v U:=us.comp Qs.contDiffOn QU
  have A₀₀(x):A x 0 0=1:=rfl
  have A₀(x)(j:Fin 2):A x 0 j.succ=0:=rfl
  have A₁(x)(i:Fin 2):A x i.succ 0=0:=rfl
  have A₂(x)(i j:Fin 2):A x i.succ j.succ=a i j (Q x):=rfl
  have B₀(x):B x 0=0:=rfl
  have B₁(x)(i:Fin 2):B x i.succ=b i (Q x):=rfl
  have aS(i j:Fin 3):ContDiffOn ℝ ∞ (fun x=>A x i j) U:=by
    cases i using Fin.cases with
    | zero=>cases j using Fin.cases <;> exact contDiffOn_const
    | succ i=>
      cases j using Fin.cases with
      | zero=> exact contDiffOn_const
      | succ j=>exact (as i j).comp Qs.contDiffOn QU
  have bS(i:Fin 3):ContDiffOn ℝ ∞ (fun x=>B x i) U:=by
    cases i using Fin.cases with
    | zero=>exact contDiffOn_const
    | succ i=>exact (bs i).comp Qs.contDiffOn QU
  have el(x:SpaceModel)(X:x∈U)(w:SpaceModel):c*‖w‖^2≤∑i:Fin 3,(∑j:Fin 3,A x i j*w j)*w i:=by
    have t:=ell (Q x) (QU X) (fun k=>w k.succ)
    have p:c*(w 0)^2≤(w 0)^2:=mul_le_of_le_one_left (sq_nonneg _) c₁
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
    try simp only [Real.norm_eq_abs,sq_abs]
    rw [mul_add]
    have first:(∑j:Fin 3,A x 0 j*w j)*w 0=(w 0)^2:=by
      rw [Fin.sum_univ_succ]
      simp only [A₀₀,A₀,one_mul,zero_mul,Finset.sum_const_zero,add_zero,pow_two]
    rw [Fin.sum_univ_succ (n:=2) (f:=fun i:Fin 3=>(∑j:Fin 3,A x i j*w j)*w i),first]
    have eq(i:Fin 2):(∑j:Fin 3,A x i.succ j*w j)*w i.succ=
       ∑j:Fin 2,a i j (Q x)*w i.succ*w j.succ:=by
      rw [Fin.sum_univ_succ]
      simp only [A₁,A₂,zero_mul,zero_add,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [eq]
    nlinarith only [p,t]
  have da(x:SpaceModel)(X:x∈U):HasFDerivAt v ((fderiv ℝ u (Q x)).comp P) x:=
    (((us.contDiffAt (oo.mem_nhds (QU X))).differentiableAt (by simp)).hasFDerivAt.comp x (P.hasFDerivAt.const_add z))
  have dz(x:SpaceModel)(X:x∈U):fderiv ℝ v x (horizonWrittenBasis 0)=0:=by
    rw [(da x X).fderiv,ContinuousLinearMap.comp_apply,show P (horizonWrittenBasis 0)=0 from angularAuxDropBasisZero,map_zero]
  have di(i:Fin 2)(x:SpaceModel)(X:x∈U):fderiv ℝ v x (horizonWrittenBasis i.succ)=∂₀ i u (Q x):=by
    rw [(da x X).fderiv,ContinuousLinearMap.comp_apply,show P (horizonWrittenBasis i.succ)=knActualAngularAxis i from angularAuxDropBasisSucc i]
    rfl
  let J(l:Fin 2)(y:E₂):ℝ:=(∑k:Fin 2,a l k y*∂₀ k u y)+b l y*u y
  let F(i:Fin 3)(x:SpaceModel):ℝ:=(∑j:Fin 3,A x i j*fderiv ℝ v x (horizonWrittenBasis j))+B x i*v x
  have f₀(x:SpaceModel)(X:x∈U):F 0 x=0:=by
    change (∑j:Fin 3,A x 0 j*fderiv ℝ v x (horizonWrittenBasis j))+B x 0*v x=0
    rw [Fin.sum_univ_succ]
    simp [A₀₀,A₀,B₀,dz x X]
  have f₁(i:Fin 2)(x:SpaceModel)(X:x∈U):F i.succ x=J i (Q x):=by
    change (∑j:Fin 3,A x i.succ j*fderiv ℝ v x (horizonWrittenBasis j))+B x i.succ*v x=_
    rw [Fin.sum_univ_succ]
    simp only [A₁,A₂,B₁,zero_mul,zero_add,di _ x X]
    rfl
  have js(i:Fin 2):ContDiffOn ℝ ∞ (J i) O:=
    (ContDiffOn.sum fun j _=>(as i j).mul ((us.fderiv_of_isOpen oo (by simp)).clm_apply contDiffOn_const)).add ((bs i).mul us)
  have hP(x:SpaceModel)(X:x∈U):(∑i:Fin 3,fderiv ℝ (F i) x (horizonWrittenBasis i))=0:=by
    have e₀:F 0=ᶠ[𝓝 x]0:=(Uo.eventually_mem X).mono (fun y Y=>f₀ y Y)
    have e₁(i:Fin 2):F i.succ=ᶠ[𝓝 x]J i∘Q:=(Uo.eventually_mem X).mono (fun y Y=>f₁ i y Y)
    have h0:fderiv ℝ (0:SpaceModel→ℝ) x=0:=by
      change fderiv ℝ (fun _:SpaceModel=>(0:ℝ)) x=0
      exact (hasFDerivAt_const (c:=(0:ℝ)) x).fderiv
    rw [Fin.sum_univ_succ,e₀.fderiv_eq (𝕜:=ℝ),h0,ContinuousLinearMap.zero_apply,zero_add]
    have q₀:=pde (Q x) (QU X)
    change (∑i:Fin 2,∂₀ i (J i) (Q x))=0 at q₀
    rw [←q₀]
    apply Finset.sum_congr rfl
    intro i _
    have h:=((js i).contDiffAt (oo.mem_nhds (QU X))).differentiableAt (by simp)
    rw [(e₁ i).fderiv_eq (𝕜:=ℝ),(h.hasFDerivAt.comp x (P.hasFDerivAt.const_add z)).fderiv,
      ContinuousLinearMap.comp_apply,show P (horizonWrittenBasis i.succ)=knActualAngularAxis i from angularAuxDropBasisSucc i]
    rfl
  obtain ⟨q,qp,zeros⟩:=
    c30rTod5_a_nonnegative_smooth_local_divergence_solution_reaching_zero_vanishes_on_an_open_smaller_ball
      A B v r c rp cp aS bS vS (fun x X=>up (Q x) (QU X)) (by simpa [v,Q0] using u0) el hP
  let T:=fun y:E₂=>angularAuxLift (y-z)
  have tc:Continuous T:=angularAuxLift.continuous.comp (continuous_id.sub continuous_const)
  have tz:T z=0:=by simp [T]
  filter_upwards [(tc.continuousAt : ContinuousAt T z) (show ball 0 q∈𝓝 (T z) by rw [tz];exact ball_mem_nhds _ qp)] with y Y
  have eq:Q (T y)=y:=by
    rw [show Q (T y)=z+angularAuxDrop (angularAuxLift (y-z)) from rfl,angularAuxDropLift]
    abel
  have h:=zeros Y
  change u (Q (T y))=0 at h
  rwa [eq] at h

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_true_nonnegative_two_dimensional_angular_density_reaching_zero_vanishes_in_its_own_germ