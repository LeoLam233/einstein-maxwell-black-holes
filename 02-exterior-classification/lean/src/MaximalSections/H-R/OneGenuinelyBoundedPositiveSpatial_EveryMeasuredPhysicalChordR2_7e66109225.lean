import C30RTod5TheUniversalPhysicalSlopeCurrentIsSmoothInTheTrueMatrixAndConormalAndHasUniformDerivativesOnEachCompactRegularPriceBookR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "R3m" => Matrix Ix3 Ix3 ℝ

private def tod5PhysicalThreeMatrixEntry (i j:Ix3):R3m→L[ℝ]ℝ:=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Ix3=>ℝ) j).comp
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Ix3=>Ix3→ℝ) i)

private theorem tod5_nonsingular_real_semidefinite_is_positive_in_its_original_spatial_slots
    (h:R3m)(u:IsUnit h.det)(s:h.PosSemidef):
    ∀v:V,v≠0→0<(∑i:Ix3,∑j:Ix3,h i j*v j*v i):=by
  intro v v0
  let x:=v.ofLp
  have x0:x≠0:=fun q=>v0 (PiLp.ext (fun i=>congrFun q i))
  have a:0≤star x ⬝ᵥ h *ᵥ x:=s.dotProduct_mulVec_nonneg x
  have notzero:star x ⬝ᵥ h *ᵥ x≠0:=by
    intro e
    have z:=s.dotProduct_mulVec_zero_iff.mp e
    have t:=congrArg (fun q:Ix3→ℝ=>h⁻¹ *ᵥ q) z
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul h u,Matrix.one_mulVec,Matrix.mulVec_zero] at t
    exact x0 t
  have q:0<star x ⬝ᵥ h *ᵥ x:=lt_of_le_of_ne a (Ne.symm notzero)
  have eq:star x ⬝ᵥ h *ᵥ x=(∑i:Ix3,∑j:Ix3,h i j*v j*v i):=by
    simp only [dotProduct,mulVec,Finset.mul_sum,Pi.star_apply,star_trivial,x]
    exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
  exact eq ▸ q

/-- For matrices that are actually spatial Gram matrices no separate
ellipticity uniformization in a scale parameter is necessary.
The determinant lower bound keeps the compact closure of their bounded
semidefinite price book positive, including every genuine chord. -/
theorem c30rTod5_one_uniform_true_spatial_gram_bound_and_its_actual_positive_determinant_margin_pay_the_inverse_symbol_at_every_original_tilt
    (B d:ℝ)(dp:0<d):
    ∃ell>0,∀h:R3m,‖h‖≤B→d≤h.det→h.PosSemidef→
      ∀v:V,ell*‖v‖^2≤∑i:Ix3,∑j:Ix3,(h⁻¹) i j*v j*v i:=by
  classical
  let S₀:Set R3m:=⋂i:Ix3,⋂j:Ix3,{h|h i j=h j i}
  let P:Set R3m:=⋂v:Ix3→ℝ,{h|0≤star v ⬝ᵥ h *ᵥ v}
  let K:Set R3m:=Metric.closedBall 0 B∩{h|d≤h.det}∩S₀∩P
  have e(i j:Ix3):ContDiff ℝ ∞ (fun h:R3m=>h i j):=(tod5PhysicalThreeMatrixEntry i j).contDiff
  have Det:Continuous (fun h:R3m=>h.det):=
    continuousOn_univ.mp (actualMatrix_det_contDiffOn univ id
       (fun i j=>(e i j).contDiffOn)).continuousOn
  have sC:IsClosed S₀:=isClosed_iInter (fun i=>isClosed_iInter (fun j=>
    isClosed_eq (e i j).continuous (e j i).continuous))
  have pC:IsClosed P:=isClosed_iInter (fun v=>by
    apply isClosed_le continuous_const
    simp only [dotProduct,mulVec]
    exact continuous_finset_sum _ (fun i _=>continuous_const.mul
      (continuous_finset_sum _ (fun j _=>(e i j).continuous.mul continuous_const))))
  have Kc:IsCompact K:=(((isCompact_closedBall 0 B).inter_right (isClosed_le continuous_const Det)).inter_right sC).inter_right pC
  have u(h:R3m)(hk:h∈K):IsUnit h.det:=isUnit_iff_ne_zero.mpr (dp.trans_le hk.1.1.2).ne'
  have c(i j:Ix3):ContinuousOn (fun h:R3m=>(h⁻¹) i j) K:=
    (actualMatrix_inverse_coefficient_contDiffOn K id (fun i j=>(e i j).contDiffOn)
      (fun h hk=>isUnit_iff_ne_zero.mp (u h hk)) i j).continuousOn
  have p(h:R3m)(hk:h∈K):∀v:V,v≠0→0<(∑i:Ix3,∑j:Ix3,(h⁻¹) i j*v j*v i):=by
    have sh:h.IsHermitian:=by
      ext i j
      change h j i=h i j
      exact (show h j i=h i j from mem_iInter.mp (mem_iInter.mp hk.1.2 j) i)
    have hP:h.PosSemidef:=Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨sh,fun v=>mem_iInter.mp hk.2 v⟩
    have ih:(h⁻¹).PosSemidef:=hP.inv
    have uh:IsUnit (h⁻¹).det:= Matrix.isUnit_nonsing_inv_det h (u h hk)
    exact tod5_nonsingular_real_semidefinite_is_positive_in_its_original_spatial_slots _ uh ih
  obtain ⟨ell,el,_,_,_,price⟩:=actualFilling_same_compact_buffer_uniform_ellipticity K Kc (fun h i j=>(h⁻¹) i j) c p
  refine ⟨ell,el,?_⟩
  intro h hB hd hP v
  have b:h∈Metric.closedBall 0 B:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hB
  have ss:h∈S₀:=by
    apply mem_iInter.mpr
    intro i
    apply mem_iInter.mpr
    intro j
    have h0:=congrArg (fun q:R3m=>q j i) hP.isHermitian.eq
    change h i j=h j i
    simpa only [Matrix.conjTranspose_apply,star_trivial] using h0
  have pp:h∈P:=mem_iInter.mpr (fun x=>hP.dotProduct_mulVec_nonneg x)
  exact price h ⟨⟨⟨b,hd⟩,ss⟩,pp⟩ v

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_uniform_true_spatial_gram_bound_and_its_actual_positive_determinant_margin_pay_the_inverse_symbol_at_every_original_tilt
