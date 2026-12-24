import C30RTod5TheSameTrueRadialCutoffsReadAllPhysicalAnnuliAndBothSignedCopies
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def c30rTod5FixedDegenerateRatioWindowCutoff (r:ℝ):ℝ:=
  1-Real.smoothTransition (4*r-1)*Real.smoothTransition ((4-r)/2)

/-- On the true fixed ratio window, the single comparison clock
has a derivative of the form dt - slope dlog(r), uniformly inside the
given physical cone. It is strictly positive on the central band
and strictly negative on the outer edges of the same small graph.
The angular variable is not changed and no estimated graph
derivative enters. -/
theorem c30rTod5_the_true_buffered_ratio_clock_uses_one_fixed_positive_aperture_and_its_strict_two_sided_height_signs
    (c:ℝ)(cp:0<c):
    ∃δ>0,∃w:ℝ→ℝ,ContDiff ℝ ∞ w ∧
      (∀r,0≤w r ∧ w r≤2*δ) ∧
      (∀r:ℝ,|r*deriv w r|≤c) ∧
      (∀r∈Icc (1/2:ℝ) 2,w r=0) ∧
      (∀r∈Icc (1/2:ℝ) 2,∀v:ℝ,|v|≤δ/2→δ/2≤v-w r+δ) ∧
      ∀r:ℝ,r≤1/4∨4≤r→∀v:ℝ,|v|≤δ/2→v-w r+δ≤ -(δ/2) := by
  let χ:=c30rTod5FixedDegenerateRatioWindowCutoff
  have χS:ContDiff ℝ ∞ χ:=
    contDiff_const.sub ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 2)))
  have χbounds(r:ℝ):0≤χ r ∧ χ r≤1:=by
    let a:=Real.smoothTransition (4*r-1)
    let b:=Real.smoothTransition ((4-r)/2)
    have ap:0≤a:=Real.smoothTransition.nonneg _
    have bp:0≤b:=Real.smoothTransition.nonneg _
    have au:a≤1:=Real.smoothTransition.le_one _
    have bu:b≤1:=Real.smoothTransition.le_one _
    change 0≤1-a*b ∧ 1-a*b≤1
    have P:=mul_le_mul au bu bp (by norm_num:0≤(1:ℝ))
    exact ⟨by linarith only [P],sub_le_self _ (mul_nonneg ap bp)⟩
  have inner(r:ℝ)(hr:r∈Icc (1/2:ℝ) 2):χ r=0:=by
    change 1-Real.smoothTransition (4*r-1)*Real.smoothTransition ((4-r)/2)=0
    rw [Real.smoothTransition.one_of_one_le (by linarith only [hr.1]:1≤4*r-1),
      Real.smoothTransition.one_of_one_le (by linarith only [hr.2]:1≤(4-r)/2)]
    norm_num
  have outer(r:ℝ)(hr:r≤1/4∨4≤r):χ r=1:=by
    change 1-Real.smoothTransition (4*r-1)*Real.smoothTransition ((4-r)/2)=1
    rcases hr with h|h
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h]:4*r-1≤0),zero_mul,sub_zero]
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h]:(4-r)/2≤0),mul_zero,sub_zero]
  let I:=Icc (1/4:ℝ) 4
  have qC:Continuous (fun r:ℝ=>|r*deriv χ r|):=
    (continuous_id.mul (χS.continuous_deriv (by simp))).abs
  obtain ⟨r₀,H₀,high⟩:=isCompact_Icc.exists_isMaxOn
    (show I.Nonempty from ⟨1,by norm_num [I]⟩) qC.continuousOn
  let A:=1+|r₀*deriv χ r₀|
  have ap:0<A:=add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  let δ:=c/(4*A)
  have dp:0<δ:=div_pos cp (mul_pos (by norm_num) ap)
  let w:=fun r:ℝ=>2*δ*χ r
  have wb:∀r∈I,|r*deriv w r|≤c:=by
    intro r hr
    have bound:|r*deriv χ r|≤A:=(high hr).trans (le_add_of_nonneg_left zero_le_one)
    change |r*deriv (fun v:ℝ=>2*δ*χ v) r|≤c
    rw [deriv_const_mul_field]
    have exactA:2*δ*A=c/2:=by dsimp only [δ];field_simp [ap.ne'] <;> ring
    calc
      _ = (2*δ)*|r*deriv χ r| := by rw [show r*(2*δ*deriv χ r)=2*δ*(r*deriv χ r) by ring,abs_mul,abs_of_nonneg (by positivity)]
      _ ≤ (2*δ)*A := mul_le_mul_of_nonneg_left bound (by positivity)
      _ ≤ c := by rw [exactA];linarith only [cp]
  refine ⟨δ,dp,w,contDiff_const.mul χS,?_,?_,?_,?_,?_⟩
  · intro r
    exact ⟨mul_nonneg (by positivity) (χbounds r).1,
      mul_le_of_le_one_right (by positivity) (χbounds r).2⟩
  · intro r
    by_cases hr:r∈I
    · exact wb r hr
    have near:w=ᶠ[𝓝 r](fun _=>2*δ):=by
      by_cases left:r<(1/4:ℝ)
      · filter_upwards [Iio_mem_nhds left] with x hx
        dsimp only [w]
        rw [outer x (Or.inl hx.le),mul_one]
      · have right:4<r:=lt_of_not_ge (fun v=>hr ⟨le_of_not_gt left,v⟩)
        filter_upwards [Ioi_mem_nhds right] with x hx
        dsimp only [w]
        rw [outer x (Or.inr hx.le),mul_one]
    rw [near.deriv_eq,deriv_const,mul_zero,abs_zero]
    exact cp.le
  · intro r hr
    dsimp only [w]
    rw [inner r hr,mul_zero]
  · intro r rr v hv
    have q:-(δ/2)≤v:=(abs_le.mp hv).1
    dsimp only [w]
    rw [inner r rr,mul_zero,sub_zero]
    linarith only [q]
  · intro r rr v hv
    have q:v≤δ/2:=(abs_le.mp hv).2
    dsimp only [w]
    rw [outer r rr,mul_one]
    linarith only [q]

/-- The height delivered by the true extreme comparison, with the
original square-root exponent, is (o(1)) in rescaled time on the
whole buffered ratio window. This estimate uses only the old
height, including every angular point reached by a moving test. -/
theorem c30rTod5_the_actual_extreme_square_root_height_bound_is_small_on_the_whole_true_buffered_scaled_ratio_window
    (B δ:ℝ)(dp:0<δ):
    ∃η>0,∀ε∈Ioo (0:ℝ) η,∀y∈Icc (1/4:ℝ) 4,∀h:ℝ,
      |h|≤B+17*(ε*y)^(-(1/2:ℝ))→|ε*h|≤δ/2 := by
  let A:=|B|+1
  have ap:0<A:=add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  let η:=min (δ/(4*A)) ((δ/136)^2)
  have eta:0<η:=lt_min (div_pos dp (mul_pos (by norm_num) ap)) (sq_pos_of_pos (by positivity))
  refine ⟨η,eta,?_⟩
  intro ε eh y hy h mh
  have yp:0<y:=(by norm_num:0<(1/4:ℝ)).trans_le hy.1
  have cap:ε≤δ/(4*A):=(eh.2.trans_le (min_le_left _ _)).le
  have Bs:ε*B≤δ/4:=by
    have R:ε*A≤δ/4:=by
      have D:= (le_div_iff₀ (show 0<4*A by positivity)).mp cap
      nlinarith only [D]
    exact (mul_le_mul_of_nonneg_left ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)) eh.1.le).trans R
  have Epos:0<Real.sqrt ε:=Real.sqrt_pos.mpr eh.1
  have Ypos:0<Real.sqrt y:=Real.sqrt_pos.mpr yp
  have half:(1/2:ℝ)≤Real.sqrt y:=by
    rw [←Real.sqrt_sq (by norm_num:0≤(1/2:ℝ))]
    exact Real.sqrt_le_sqrt (by nlinarith only [hy.1])
  have rpow:(ε*y)^(-(1/2:ℝ))=(Real.sqrt ε*Real.sqrt y)⁻¹:=by
    rw [Real.rpow_neg (mul_nonneg eh.1.le yp.le),←Real.sqrt_eq_rpow,Real.sqrt_mul eh.1.le]
  have scale:ε*(17*(ε*y)^(-(1/2:ℝ)))=17*Real.sqrt ε/Real.sqrt y:=by
    rw [rpow]
    field_simp [Epos.ne',Ypos.ne']
    nlinarith only [Real.sq_sqrt eh.1.le]
  have limit:Real.sqrt ε≤δ/136:=by
    have p:0≤δ/136:=by positivity
    rw [←Real.sqrt_sq p]
    exact Real.sqrt_le_sqrt (eh.2.trans_le (min_le_right _ _)).le
  have price:17*Real.sqrt ε/Real.sqrt y≤δ/4:=by
    apply (div_le_iff₀ Ypos).mpr
    nlinarith only [limit,mul_le_mul_of_nonneg_right half (show 0≤δ/4 by positivity)]
  rw [abs_mul,abs_of_pos eh.1]
  calc
    _ ≤ ε*(B+17*(ε*y)^(-(1/2:ℝ))) := mul_le_mul_of_nonneg_left mh eh.1.le
    _ = ε*B+17*Real.sqrt ε/Real.sqrt y := by rw [mul_add,scale]
    _ ≤ δ/2 := by linarith only [Bs,price]

/-- At the point itself the wall has the same physical conormal
as the logarithmic test with the slope frozen there. There is no
differentiation of a position-dependent slope times log radius. -/
theorem c30rTod5_the_actual_degenerate_ratio_wall_differential_matches_the_temporal_logarithmic_test_with_its_slope_frozen_at_each_true_point
    {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
    (T R:X→L[ℝ]ℝ)(f:X→ℝ)(w:ℝ→ℝ)(δ:ℝ)(z:X)
    (rp:0<R z)(fD:HasFDerivAt f T z)(wD:DifferentiableAt ℝ w (R z)):
    let a:= -(R z)*deriv w (R z)
    (∀slope:ℝ,∀g:X→ℝ,HasFDerivAt g (T+(slope/(R z)) • R) z→slope=a→
      fderiv ℝ (fun x=>f x-w (R x)+δ) z=fderiv ℝ g z) := by
  intro a slope g gD eq
  have h:HasFDerivAt (fun x=>f x-w (R x)+δ)
      (T-(fderiv ℝ w (R z)).comp R) z:=
    (fD.sub (wD.hasFDerivAt.comp z R.hasFDerivAt)).add_const δ
  have q:slope/(R z)= -(deriv w (R z)):=by
    rw [eq]
    dsimp only [a]
    field_simp [rp.ne']
  rw [h.fderiv,gD.fderiv]
  ext v
  change T v-fderiv ℝ w (R z) (R v)=T v+(slope/(R z))*R v
  have e:fderiv ℝ w (R z) (R v)=R v*deriv w (R z):=by
    rw [wD.hasDerivAt.hasFDerivAt.fderiv]
    rfl
  rw [q,e]
  ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_buffered_ratio_clock_uses_one_fixed_positive_aperture_and_its_strict_two_sided_height_signs

#print axioms EMClassification.Tod4.c30rTod5_the_actual_extreme_square_root_height_bound_is_small_on_the_whole_true_buffered_scaled_ratio_window

#print axioms EMClassification.Tod4.c30rTod5_the_actual_degenerate_ratio_wall_differential_matches_the_temporal_logarithmic_test_with_its_slope_frozen_at_each_true_point
