import C30RTod5TheActualNonstationaryRindlerRectanglePaysTheSameOldGraphItsOriginalCentralTimeAngleWithoutAnyBoundarySlopeR4

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

/-- In a fixed physical comparison cube, a genuinely small graph
uses a small quadratic clock wall within any already established
dual aperture. The wall is zero along an interior level, is strictly
negative along the actual artificial boundary, and agrees with the
original time covector at the center. The cube and its retraction
do not depend on the positive blowup scale. -/
theorem c30rTod5_one_fixed_small_physical_wall_of_the_actual_extreme_zoom_has_its_whole_compact_buffer_and_true_clock_derivative
    (p:V)(r η:ℝ)(rp:0<r)(ηp:0<η):
    let K:={x:V|∀i:Ix3,|x i-p i|≤r}
    let m:=η*r/12
    let φ:=fun z:E=>z 0+m/2-(m/r^2)*∑i:Ix3,(z i.succ-p i)^2
    ∃P:V→V,IsCompact K ∧ Continuous P ∧ (∀x,P x∈K) ∧ EqOn P id K ∧ 0<m ∧
      ContDiff ℝ ∞ φ ∧
      (∀z:E,fderiv ℝ φ z (eAxis 0)=1) ∧
      (∀z:E,(actualAxisRepack z).2∈K→∀i:Ix4,
        |graphActualClockCovector φ z i-graphActualClockCovector (axisRead 0) z i|≤η) ∧
      (∀t:ℝ,fderiv ℝ φ (actualAxisRepack.symm (t,p))=axisRead 0) ∧
      ∀h:V→ℝ,(∀x∈K,|h x|≤m/4)→
        (∀x∈K,φ (actualGraphTiltedRepackImmersion h x)≤m) ∧
        (∀x∈K\interior K,φ (actualGraphTiltedRepackImmersion h x)≤0) ∧
        p∈K ∧ m/4≤φ (actualGraphTiltedRepackImmersion h p):=by
  intro K m φ
  have mp:0<m:=div_pos (mul_pos ηp rp) (by norm_num)
  have hK(x:V):x∈K↔∀i:Ix3,x i∈Icc (p i-r) (p i+r):=by
    constructor
    · intro hx i
      have z:=abs_le.mp (hx i)
      exact ⟨by linarith only [z.1],by linarith only [z.2]⟩
    · intro hx i
      exact abs_le.mpr ⟨by linarith only [(hx i).1],by linarith only [(hx i).2]⟩
  let D:Ix3→Set ℝ:=fun i=>Icc (p i-r) (p i+r)
  have Kc:IsCompact K:=by
    have eq:K=WithLp.toLp 2 '' (univ.pi D):=by
      ext x
      rw [hK]
      constructor
      · intro h
        exact ⟨x.ofLp,mem_pi.mpr (fun i _=>h i),rfl⟩
      · rintro ⟨y,hy,rfl⟩ i
        exact (mem_pi.mp hy) i (mem_univ i)
    rw [eq]
    exact (isCompact_univ_pi (fun _=>isCompact_Icc)).image (PiLp.continuous_toLp 2 (fun _:Ix3=>ℝ))
  let P:V→V:=fun x=>WithLp.toLp 2 (fun i=>max (p i-r) (min (p i+r) (x i)))
  have Pc:Continuous P:=
    (PiLp.continuous_toLp 2 (fun _:Ix3=>ℝ)).comp (continuous_pi (fun i=>
      continuous_const.max (continuous_const.min (show V→L[ℝ]ℝ from PiLp.proj 2 (fun _:Ix3=>ℝ) i).continuous)))
  have PK(x:V):P x∈K:=(hK (P x)).mpr (fun i=>by
    change p i-r≤max (p i-r) (min (p i+r) (x i)) ∧ max (p i-r) (min (p i+r) (x i))≤p i+r
    exact ⟨le_max_left _ _,max_le (by linarith only [rp]) (min_le_left _ _)⟩)
  have fix:EqOn P id K:=by
    intro x hx
    apply PiLp.ext
    intro i
    have c:=(hK x).mp hx i
    change max (p i-r) (min (p i+r) (x i))=x i
    rw [min_eq_right c.2,max_eq_right c.1]
  have pK:p∈K:=fun i=>by rw [sub_self,abs_zero];exact rp.le
  have φS:ContDiff ℝ ∞ φ:=by
    let f:=fun z:E=>∑i:Ix3,(z i.succ-p i)^2
    have fs:ContDiff ℝ ∞ f:=by
      apply contDiffOn_univ.mp
      exact ContDiffOn.sum (fun i _=>(((axisRead i.succ).contDiff.sub contDiff_const).pow 2).contDiffOn)
    exact ((axisRead 0).contDiff.add contDiff_const).sub (contDiff_const.mul fs)
  let T:=fun z:E=>∑i:Ix3,(2*(z i.succ-p i)) • axisRead i.succ
  have deriv(z:E):fderiv ℝ φ z=axisRead 0-(m/r^2) • T z:=by
    have q(i:Ix3):HasFDerivAt (fun y:E=>(y i.succ-p i)^2) ((2*(z i.succ-p i)) • axisRead i.succ) z:=by
      have A:HasFDerivAt (axisRead i.succ) (axisRead i.succ) z:=(axisRead i.succ).hasFDerivAt
      change HasFDerivAt (fun y:E=>((axisRead i.succ) y-p i)^2)
        ((2*((axisRead i.succ) z-p i)) • axisRead i.succ) z
      have d:(2:ℕ) • ((axisRead i.succ) z-p i)^(2-1)=2*((axisRead i.succ) z-p i):=by
        norm_num [two_nsmul] <;> ring
      rw [←d]
      exact (A.sub_const (p i)).pow 2
    have e:HasFDerivAt (fun y:E=>∑i:Ix3,(y i.succ-p i)^2) (T z) z:=
      HasFDerivAt.fun_sum (fun i _=>q i)
    have s:HasFDerivAt φ (axisRead 0-(m/r^2) • T z) z:=by
      have A:HasFDerivAt (axisRead 0) (axisRead 0) z:=(axisRead 0).hasFDerivAt
      change HasFDerivAt
        ((fun y:E=>axisRead 0 y+m/2) - ((m/r^2):ℝ) • (fun y:E=>∑i:Ix3,(y i.succ-p i)^2))
        (axisRead 0-((m/r^2):ℝ) • T z) z
      exact (A.add_const (m/2)).sub (e.const_smul (m/r^2))
    exact s.fderiv
  have basis(i j:Ix4):axisRead i (eAxis j)=if i=j then 1 else 0:=by
    simp [axisRead,eAxis,eq_comm]
  have zero(i:Ix3):axisRead i.succ (eAxis 0)=0:=by
    rw [basis,if_neg i.succ_ne_zero]
  have one(z:E):fderiv ℝ φ z (eAxis 0)=1:=by
    rw [deriv]
    simp [T,basis,zero,ContinuousLinearMap.sum_apply]
  have c0:0≤m/r^2:=div_nonneg mp.le (sq_nonneg _)
  have cov(z:E)(zK:(actualAxisRepack z).2∈K)(j:Ix4):
      |graphActualClockCovector φ z j-graphActualClockCovector (axisRead 0) z j|≤η:=by
    have slope(i:Ix3):|z i.succ-p i|≤r:=zK i
    have ax(i:Ix3):|axisRead i.succ (eAxis j)|≤1:=by rw [basis];split_ifs <;> norm_num
    have TT:|T z (eAxis j)|≤6*r:=by
      simp only [T,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      calc
        _≤∑i:Ix3,|2*(z i.succ-p i)*axisRead i.succ (eAxis j)|:=Finset.abs_sum_le_sum_abs _ _
        _≤∑i:Ix3,2*r:=Finset.sum_le_sum (fun i _=>by
          rw [abs_mul,abs_mul,abs_of_pos (by norm_num:0<(2:ℝ))]
          have t : (2*|z i.succ-p i|)*|axisRead i.succ (eAxis j)|≤(2*r)*1:=
            mul_le_mul (mul_le_mul_of_nonneg_left (slope i) (by norm_num : (0:ℝ)≤2)) (ax i)
              (abs_nonneg (axisRead i.succ (eAxis j))) (mul_nonneg (by norm_num : (0:ℝ)≤2) rp.le)
          simpa only [mul_one] using t)
        _=6*r:=by norm_num [Ix3,Finset.sum_const,nsmul_eq_mul] <;> ring
    change |fderiv ℝ φ z (eAxis j)-fderiv ℝ (axisRead 0) z (eAxis j)|≤η
    rw [deriv,(axisRead 0).fderiv,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,sub_sub_cancel_left,abs_neg,abs_mul,abs_of_nonneg c0]
    apply (mul_le_mul_of_nonneg_left TT c0).trans
    have eq:m/r^2*(6*r)=η/2:=by dsimp only [m];field_simp [rp.ne'] <;> ring
    rw [eq]
    linarith
  have center(t:ℝ):fderiv ℝ φ (actualAxisRepack.symm (t,p))=axisRead 0:=by
    rw [deriv]
    have a(i:Ix3):(actualAxisRepack.symm (t,p)) i.succ=p i:=rfl
    simp [T,a]
  refine ⟨P,Kc,Pc,PK,fix,mp,φS,one,cov,center,?_⟩
  intro h hk
  have H(x:V):φ (actualGraphTiltedRepackImmersion h x)=h x+m/2-(m/r^2)*∑i:Ix3,(x i-p i)^2:=rfl
  refine ⟨?_,?_,pK,?_⟩
  · intro x hx
    rw [H]
    have t:0≤(m/r^2)*(∑i:Ix3,(x i-p i)^2):=
      mul_nonneg c0 (Finset.sum_nonneg (fun i _=>sq_nonneg (x i-p i)))
    linarith only [(abs_le.mp (hk x hx)).2,t,mp]
  · intro x hx
    have some:∃i:Ix3,r≤|x i-p i|:=by
      by_contra! h
      have nb(i:Ix3):∀ᶠ y in 𝓝 x,|y i-p i|<r:=
        (isOpen_lt ((show V→L[ℝ]ℝ from PiLp.proj 2 (fun _:Ix3=>ℝ) i).continuous.sub continuous_const).abs
          continuous_const).eventually_mem (h i)
      exact hx.2 (mem_interior_iff_mem_nhds.mpr ((Filter.eventually_all.mpr nb).mono (fun y H i=>(H i).le)))
    obtain ⟨i,hi⟩:=some
    have eq:|x i-p i|=r:=le_antisymm (hx.1 i) hi
    have s:r^2≤∑i:Ix3,(x i-p i)^2:=by
      rw [←eq,sq_abs]
      exact Finset.single_le_sum (fun j _=>sq_nonneg (x j-p j)) (Finset.mem_univ i)
    have prod:m≤(m/r^2)*∑i:Ix3,(x i-p i)^2:=by
      calc
        m=(m/r^2)*r^2:=(div_mul_cancel₀ _ (pow_ne_zero _ rp.ne')).symm
        _≤ (m/r^2)*∑i:Ix3,(x i-p i)^2:=mul_le_mul_of_nonneg_left s c0
    rw [H]
    linarith only [(abs_le.mp (hk x hx.1)).2,prod,mp]
  · rw [H]
    simp only [sub_self,zero_pow (by decide:2≠0),Finset.sum_const_zero,mul_zero,sub_zero]
    linarith only [(abs_le.mp (hk p pK)).1]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_fixed_small_physical_wall_of_the_actual_extreme_zoom_has_its_whole_compact_buffer_and_true_clock_derivative
