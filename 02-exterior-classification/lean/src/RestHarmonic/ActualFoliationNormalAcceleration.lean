import TOD4_HORIZONTAL_RAYCHAUDHURI_FRAME_R2
import TOD4_KOMAR_ACTUAL_TWO_R2

/-! The normal one-form of the true foliation of the original
maximal section is −N dt in its adapted physical chart. Its
ordinary exterior derivative gives the spatial acceleration
dN/N. This avoids solving any extra flow for the tangential shift. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 ContinuousLinearMap
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem rest_mass_foliation_normal_covector_reads_time
    (G : Cov2) (n : SpaceTimeModel→SpaceTimeModel) (N : SpaceTimeModel→ℝ)
    (x u : SpaceTimeModel)
    (L : ∀ i : Ix4,writtenKillingOne G n x i=if i=0 then -N x else 0) :
    chartB G x (n x) u= -N x*u 0 := by
  let B := chartB G x (n x)
  have E (i : Ix4) : B (eAxis i)= (if i=0 then -N x else 0) := L i
  calc
    _=∑ i : Ix4,u i*B (eAxis i) := by
      change B u=_
      conv_lhs => rw [←sum_smul_eAxis u]
      simp only [map_sum,map_smul,smul_eq_mul]
    _=_ := by
      simp only [E]
      rw [Finset.sum_eq_single 0]
      · rw [ite_eq_left rfl,mul_comm]
      · intro i _ hi
        rw [ite_eq_right hi,mul_zero]
      · simp

theorem rest_mass_foliation_normal_acceleration_and_tangential_symmetry
    (G : Cov2) (n : SpaceTimeModel→SpaceTimeModel) (N : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (M : MetricConnectionAt G x) (hn : DifferentiableAt ℝ n x)
    (Npos : 0<N x)
    (unit : ∀ᶠ y in 𝓝 x,chartB G y (n y) (n y)= -1)
    (lower : ∀ᶠ y in 𝓝 x,∀ i : Ix4,writtenKillingOne G n y i=if i=0 then -N y else 0) :
    let A := chartCovariantVectorSlot G n x
    let a := A (n x)
    a 0=0 ∧ (∀ i : Ix3,chartB G x a (eAxis i.succ)=chartPartial N x i.succ/N x) ∧
      ∀ u v : SpaceTimeModel,u 0=0→v 0=0→
        chartB G x (A u) v=chartB G x (A v) u := by
  let A := chartCovariantVectorSlot G n x
  let a := A (n x)
  have B0 (u : SpaceTimeModel) : chartB G x (n x) (A u)=0 :=
    actualUnitNormal_nabla_is_horizontal G n x u M hn unit
  have Ay0 : a 0=0 := by
    have h := B0 (n x)
    rw [rest_mass_foliation_normal_covector_reads_time G n N x a lower.self_of_nhds] at h
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr Npos.ne')
  have n0 : n x 0=(N x)⁻¹ := by
    have h := (rest_mass_foliation_normal_covector_reads_time G n N x (n x) lower.self_of_nhds).symm.trans
      unit.self_of_nhds
    rw [←one_div]
    apply (eq_div_iff Npos.ne').2
    nlinarith only [h]
  have D (i j : Ix4) :
      chartPartial (fun y=>writtenKillingOne G n y j) x i=
        if j=0 then -chartPartial N x i else 0 := by
    by_cases h : j=0
    · subst j
      have E : (fun y=>writtenKillingOne G n y 0)=ᶠ[𝓝 x](fun y=>-N y) :=
        lower.mono (fun y H=>by
          change writtenKillingOne G n y 0= -N y
          have I := H 0
          rw [ite_eq_left (show (0:Ix4)=0 from rfl)] at I
          exact I)
      unfold chartPartial
      rw [E.fderiv_eq,fderiv_fun_neg,neg_apply,ite_eq_left rfl]
    · have E : (fun y=>writtenKillingOne G n y j)=ᶠ[𝓝 x](fun _=>(0:ℝ)) :=
        lower.mono (fun y H=>by simpa only [ite_eq_right h] using H j)
      unfold chartPartial
      rw [E.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv,zero_apply,ite_eq_right h]
  have S (i j : Ix4) :
      chartB G x (A (eAxis i)) (eAxis j)-chartB G x (A (eAxis j)) (eAxis i)=
        (if i=0 then chartPartial N x j else 0)-(if j=0 then chartPartial N x i else 0) := by
    have u := chartPartial_writtenKillingOne G n x M hn i j
    have v := chartPartial_writtenKillingOne G n x M hn j i
    rw [D] at u v
    rw [M.torsion (eAxis j) (eAxis i)] at v
    change (if j=0 then -chartPartial N x i else 0)=
      chartB G x (A (eAxis i)) (eAxis j)+chartB G x (n x) (chartGamma G x (eAxis i) (eAxis j)) at u
    change (if i=0 then -chartPartial N x j else 0)=
      chartB G x (A (eAxis j)) (eAxis i)+chartB G x (n x) (chartGamma G x (eAxis i) (eAxis j)) at v
    by_cases hi : i=0 <;> by_cases hj : j=0
    · simp only [ite_eq_left hi,ite_eq_left hj] at u v ⊢
      linarith only [u,v]
    · simp only [ite_eq_left hi,ite_eq_right hj] at u v ⊢
      linarith only [u,v]
    · simp only [ite_eq_right hi,ite_eq_left hj] at u v ⊢
      linarith only [u,v]
    · simp only [ite_eq_right hi,ite_eq_right hj] at u v ⊢
      linarith only [u,v]
  have L (u v : SpaceTimeModel) :
      chartB G x (A u) v-chartB G x (A v) u=
        u 0*(fderiv ℝ N x) v-v 0*(fderiv ℝ N x) u := by
    let B := chartB G x
    let C : SpaceTimeModel→L[ℝ] SpaceTimeModel→L[ℝ]ℝ := B.comp A
    have e0 (i : Ix4) : (eAxis i) 0=(if i=0 then 1 else 0) := by
      change (if (0:Ix4)=i then (1:ℝ) else 0)=_
      by_cases h : i=0
      · subst i
        rfl
      · rw [ite_eq_right (Ne.symm h),ite_eq_right h]
    have E (i j : Ix4) : C (eAxis i) (eAxis j)-C (eAxis j) (eAxis i)=
        (eAxis i) 0*(fderiv ℝ N x) (eAxis j)-(eAxis j) 0*(fderiv ℝ N x) (eAxis i) := by
      change chartB G x (A (eAxis i)) (eAxis j)-chartB G x (A (eAxis j)) (eAxis i)=
        (eAxis i) 0*chartPartial N x j-(eAxis j) 0*chartPartial N x i
      rw [S i j,e0 i,e0 j]
      by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [hi,hj]
    have ax0 (w : SpaceTimeModel) : axisRead 0 w=w 0 := rfl
    have T (j : Ix4) : C u (eAxis j)-C (eAxis j) u=
        u 0*(fderiv ℝ N x) (eAxis j)-(eAxis j) 0*(fderiv ℝ N x) u := by
      change C u (eAxis j)-C (eAxis j) u=(axisRead 0 u)*(fderiv ℝ N x) (eAxis j)-
        (eAxis j) 0*(fderiv ℝ N x) u
      rw [←sum_smul_eAxis u]
      simp only [map_smul,map_sum,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul,
        ←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [ax0]
      linear_combination u i*E i j
    change C u v-C v u=u 0*(fderiv ℝ N x) v-(axisRead 0 v)*(fderiv ℝ N x) u
    rw [←sum_smul_eAxis v]
    simp only [map_smul,map_sum,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul,
      ←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [ax0]
    linear_combination v j*T j
  refine ⟨Ay0,?_,?_⟩
  · intro i
    have E := L (n x) (eAxis i.succ)
    have EI : (eAxis i.succ) 0=0 := by simp [eAxis,(Ne.symm (Fin.succ_ne_zero i))]
    rw [EI,n0,M.symm (A (eAxis i.succ)) (n x),B0,sub_zero,zero_mul,sub_zero] at E
    change chartB G x a (eAxis i.succ)=(N x)⁻¹*chartPartial N x i.succ at E
    exact E.trans (by ring)
  · intro u v hu hv
    have E := L u v
    rw [hu,hv,zero_mul,zero_mul,sub_zero] at E
    exact sub_eq_zero.mp E

#print axioms rest_mass_foliation_normal_covector_reads_time
#print axioms rest_mass_foliation_normal_acceleration_and_tangential_symmetry
end
end EMClassification.Tod3.RestHarmonic
