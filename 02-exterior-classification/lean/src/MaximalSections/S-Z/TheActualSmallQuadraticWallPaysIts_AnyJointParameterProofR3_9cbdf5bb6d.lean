import C30RTod5TheGenuineSmallExtremeComparisonWallHasItsOwnCompactPhysicalBufferApertureAndCentralTimeCoframeR5

namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "D" => @normActualOrdinaryPartial E _ _

def c30rTod5OriginalSmallExtremeClock (m r:ℝ)(p:V)(z:E):ℝ:=
  z 0+m/2-(m/r^2)*∑i:Ix3,(z i.succ-p i)^2

/-- The clock wall is a literal quadratic in the true spatial
coordinates. Its time covector is exactly affine and hence its
third ambient derivative is zero on the whole original room.
Use the true cube belonging to each actual center, not a
joint smooth extension in a scale or an angular label. -/
theorem c30rTod5_the_same_explicit_small_clock_wall_has_uniform_native_three_jet_prices_on_every_one_of_its_own_physical_comparison_cubes
    (r η:ℝ)(rp:0<r)(ηp:0<η):
    let m:=η*r/12
    let Φ:=c30rTod5OriginalSmallExtremeClock m r
    (∀p:V,ContDiff ℝ ∞ (Φ p)) ∧
    ∃C≥0,∀p:V,∀z:E,(∀i:Ix3,|z i.succ-p i|≤r)→
      (∀i:Ix4,|graphActualClockCovector (Φ p) z i|≤C) ∧
      (∀i j:Ix4,|D (fun x=>graphActualClockCovector (Φ p) x i) (eAxis j) z|≤C) ∧
      (∀i j k:Ix4,|D (D (fun x=>graphActualClockCovector (Φ p) x i) (eAxis j)) (eAxis k) z|≤C):=by
  intro m Φ
  have mp:0<m:=div_pos (mul_pos ηp rp) (by norm_num)
  let C:=1+η+6*(m/r^2)
  have c0:0≤m/r^2:=div_nonneg mp.le (sq_nonneg _)
  have C0:0≤C:=by dsimp only [C];linarith only [ηp,c0]
  have ΦS(p:V):ContDiff ℝ ∞ (Φ p):=by
    let f:=fun z:E=>∑i:Ix3,(z i.succ-p i)^2
    have fs:ContDiff ℝ ∞ f:=by
      apply contDiffOn_univ.mp
      exact ContDiffOn.sum (fun i _=>(((axisRead i.succ).contDiff.sub contDiff_const).pow 2).contDiffOn)
    exact ((axisRead 0).contDiff.add contDiff_const).sub (contDiff_const.mul fs)
  refine ⟨ΦS,C,C0,?_⟩
  intro p z zR
  let T:=fun z:E=>∑i:Ix3,(2*(z i.succ-p i)) • axisRead i.succ
  have deriv(z:E):fderiv ℝ (Φ p) z=axisRead 0-(m/r^2) • T z:=by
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
    have s:HasFDerivAt (Φ p) (axisRead 0-(m/r^2) • T z) z:=by
      have A:HasFDerivAt (axisRead 0) (axisRead 0) z:=(axisRead 0).hasFDerivAt
      change HasFDerivAt
        ((fun y:E=>axisRead 0 y+m/2) - ((m/r^2):ℝ) • (fun y:E=>∑i:Ix3,(y i.succ-p i)^2))
        (axisRead 0-((m/r^2):ℝ) • T z) z
      exact (A.add_const (m/2)).sub (e.const_smul (m/r^2))
    exact s.fderiv
  have basis(i j:Ix4):axisRead i (eAxis j)=if i=j then 1 else 0:=by
    simp [axisRead,eAxis,eq_comm]
  have ax(i j:Ix4):|axisRead i (eAxis j)|≤1:=by
    rw [basis]
    split_ifs <;> norm_num
  let B(i:Ix4)(l:Ix3):ℝ:=(m/r^2)*(2*axisRead l.succ (eAxis i))
  let H(i:Ix4)(y:E):ℝ:=axisRead 0 (eAxis i) -
    ∑l:Ix3,B i l*(axisRead l.succ y-p l)
  have Hread(i:Ix4)(y:E):graphActualClockCovector (Φ p) y i=H i y:=by
    change fderiv ℝ (Φ p) y (eAxis i)=H i y
    rw [deriv]
    simp only [H,T,B,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply,smul_eq_mul,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun l _=>by
      change (m/r^2)*((2*((axisRead l.succ) y-p l))*axisRead l.succ (eAxis i))=
        (m/r^2)*(2*axisRead l.succ (eAxis i))*((axisRead l.succ) y-p l)
      ring)
  let J(i:Ix4):E→L[ℝ]ℝ:= -∑l:Ix3,(B i l) • axisRead l.succ
  have Hder(i:Ix4)(y:E):fderiv ℝ (H i) y=J i:=by
    have di(l:Ix3):HasFDerivAt (fun z:E=>B i l*(axisRead l.succ z-p l))
        ((B i l) • axisRead l.succ) y:=
      (((axisRead l.succ).hasFDerivAt).sub_const (p l)).const_smul (B i l)
    have totalDeriv:HasFDerivAt (fun z:E=>∑l:Ix3,B i l*(axisRead l.succ z-p l))
        (∑l:Ix3,(B i l) • axisRead l.succ) y:=
      HasFDerivAt.fun_sum (fun l _=>di l)
    have out:HasFDerivAt (H i) (J i) y:=by
      unfold H J
      change HasFDerivAt ((fun _:E=>axisRead 0 (eAxis i)) -
        (fun z:E=>∑l:Ix3,B i l*(axisRead l.succ z-p l))) (-∑l:Ix3,(B i l) • axisRead l.succ) y
      convert (hasFDerivAt_const (c:=axisRead 0 (eAxis i)) y).sub totalDeriv using 1
      simp
    exact out.fderiv
  have fd(i j:Ix4):D (fun x=>graphActualClockCovector (Φ p) x i) (eAxis j)=fun _=>J i (eAxis j):=by
    funext y
    change fderiv ℝ (fun x=>graphActualClockCovector (Φ p) x i) y (eAxis j)=J i (eAxis j)
    rw [funext (Hread i),Hder]
  have cI:∀i j:Ix4,|J i (eAxis j)|≤6*(m/r^2):=by
    intro i j
    simp only [J,ContinuousLinearMap.neg_apply,abs_neg,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul]
    calc
      _≤∑l:Ix3,|B i l*axisRead l.succ (eAxis j)|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑l:Ix3,(2*(m/r^2)):=Finset.sum_le_sum (fun l _=>by
        dsimp only [B]
        rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg c0,abs_of_pos (by norm_num:0<(2:ℝ))]
        have a:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ax l.succ i) (by norm_num:0≤(2:ℝ))) c0
        have h:=mul_le_mul a (ax l.succ j) (abs_nonneg _) (by positivity)
        exact h.trans_eq (by ring))
      _=6*(m/r^2):=by norm_num [Ix3,Finset.sum_const,nsmul_eq_mul] <;> ring
  obtain ⟨_,_,_,_,_,_,_,_,ap,_,_⟩:=
    c30rTod5_one_fixed_small_physical_wall_of_the_actual_extreme_zoom_has_its_whole_compact_buffer_and_true_clock_derivative
      p r η rp ηp
  refine ⟨?_,?_,?_⟩
  · intro i
    have h:|graphActualClockCovector (Φ p) z i-graphActualClockCovector (axisRead 0) z i|≤η:=
      ap z (show (actualAxisRepack z).2∈{x:V|∀i:Ix3,|x i-p i|≤r} from zR) i
    have v:|graphActualClockCovector (axisRead 0) z i|≤1:=by
      change |fderiv ℝ (axisRead 0) z (eAxis i)|≤1
      rw [(axisRead 0).fderiv]
      exact ax 0 i
    have t:=abs_add_le (graphActualClockCovector (Φ p) z i-graphActualClockCovector (axisRead 0) z i)
      (graphActualClockCovector (axisRead 0) z i)
    rw [sub_add_cancel] at t
    exact t.trans ((add_le_add h v).trans (by dsimp only [C];linarith only [c0]))
  · intro i j
    rw [fd]
    exact (cI i j).trans (by dsimp only [C];linarith only [ηp])
  · intro i j k
    rw [fd]
    change |fderiv ℝ (fun _:E=>J i (eAxis j)) z (eAxis k)|≤C
    have qq:fderiv ℝ (fun _:E=>J i (eAxis j)) z=0:=(hasFDerivAt_const (c:=J i (eAxis j)) z).fderiv
    rw [qq]
    change |(0:ℝ)|≤C
    rwa [abs_zero]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_explicit_small_clock_wall_has_uniform_native_three_jet_prices_on_every_one_of_its_own_physical_comparison_cubes
