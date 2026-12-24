import C30RTod5TheRealOldLogRimChoosesItsFixedCompleteWallBeforeTheNativeAmbientWeightsAndUsesItsActualPhysicalClockOnTheWholeRoomR6

namespace EMClassification.Tod4
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def c30rTod5CenteredRealFixedLogOrAngleWall (a x:ℝ):ℝ:=
  c30rTod5TrueFixedLogarithmicWallHeight a 0 x-a

theorem c30rTod5_actual_old_wall_uses_independent_radial_and_angular_widths_and_has_zero_physical_spatial_slope_at_its_center
    (B c_r c_θ:ℝ)(Br:0≤B)(cr:0<c_r)(cθ:0<c_θ):
    let w_r:=c30rTod5CenteredRealFixedLogOrAngleWall c_r
    let w_θ:=c30rTod5CenteredRealFixedLogOrAngleWall c_θ
    let R:=1+(2*B+2)/c_r
    let A:=1+(2*B+2)/c_θ
    let φ(t z x y:ℝ):ℝ:=t+B+1-w_r z-w_θ x-w_θ y
    0<R ∧ 0<A ∧ ContDiff ℝ ∞ w_r ∧ ContDiff ℝ ∞ w_θ ∧
    (∀r,|deriv w_r r|≤c_r) ∧ (∀r,|deriv w_θ r|≤c_θ) ∧ deriv w_r 0=0 ∧ deriv w_θ 0=0 ∧
    (∀t:ℝ,|t|≤B→1≤φ t 0 0 0) ∧
    (∀t z x y:ℝ,|t|≤B→(R≤|z|∨A≤|x|∨A≤|y|)→φ t z x y≤ -1) :=by
  intro wr wa R A φ
  have H2:0<2*B+2:=by linarith only [Br]
  have Rp:0<R:=add_pos zero_lt_one (div_pos H2 cr)
  have Ap:0<A:=add_pos zero_lt_one (div_pos H2 cθ)
  have sm(a:ℝ):ContDiff ℝ ∞ (c30rTod5CenteredRealFixedLogOrAngleWall a):=
    (c30rTod5_the_true_fixed_logarithmic_wall_smooth a 0).sub contDiff_const
  have D(a x:ℝ):deriv (c30rTod5CenteredRealFixedLogOrAngleWall a) x=a*(x/actualNHRegularAbs 1 x):=by
    change deriv (fun z=>c30rTod5TrueFixedLogarithmicWallHeight a 0 z-a) x=_
    rw [deriv_sub_const,c30rTod5_the_true_fixed_logarithmic_wall_has_the_exact_actual_real_derivative,sub_zero]
  have d(a:ℝ)(ap:0≤a)(x:ℝ):|deriv (c30rTod5CenteredRealFixedLogOrAngleWall a) x|≤a:=by
    change |deriv (fun z=>c30rTod5TrueFixedLogarithmicWallHeight a 0 z-a) x|≤a
    rw [deriv_sub_const]
    exact c30rTod5_the_true_fixed_logarithmic_wall_uses_no_more_than_its_chosen_real_cone_aperture a 0 ap x
  have nonneg(a:ℝ)(ap:0≤a)(x:ℝ):0≤c30rTod5CenteredRealFixedLogOrAngleWall a x:=by
    change 0≤a*Real.sqrt ((x-0)^2+(1:ℝ)^2)-a
    have s:1≤Real.sqrt ((x-0)^2+(1:ℝ)^2):=calc
      1=Real.sqrt (1:ℝ):=Real.sqrt_one.symm
      _≤_:=Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg (x-0)])
    exact sub_nonneg.mpr (by simpa only [mul_one] using mul_le_mul_of_nonneg_left s ap)
  have wallZero(a:ℝ):c30rTod5CenteredRealFixedLogOrAngleWall a 0=0:=by
    simp [c30rTod5CenteredRealFixedLogOrAngleWall,c30rTod5TrueFixedLogarithmicWallHeight,actualNHRegularAbs]
  have up(a:ℝ)(ap:0<a)(x:ℝ)(hx:1+(2*B+2)/a≤|x|):2*B+2≤c30rTod5CenteredRealFixedLogOrAngleWall a x:=by
    have p:|x|≤actualNHRegularAbs 1 (x-0):=by
      simpa only [sub_zero] using (actualNH_regularAbs_stays_between_abs_and_abs_plus_param 1 x zero_lt_one).1
    have hx':(2*B+2)/a≤|x|-1:=by linarith only [hx]
    have lhs:2*B+2≤(|x|-1)*a:=(div_le_iff₀ ap).mp hx'
    have rhs:=mul_le_mul_of_nonneg_left p ap.le
    change 2*B+2≤a*actualNHRegularAbs 1 (x-0)-a
    nlinarith only [lhs,rhs]
  refine ⟨Rp,Ap,sm c_r,sm c_θ,d _ cr.le,d _ cθ.le,?_,?_,?_,?_⟩
  · change deriv (c30rTod5CenteredRealFixedLogOrAngleWall c_r) 0=0
    rw [D,zero_div,mul_zero]
  · change deriv (c30rTod5CenteredRealFixedLogOrAngleWall c_θ) 0=0
    rw [D,zero_div,mul_zero]
  · intro t ht
    have low:= (abs_le.mp ht).1
    dsimp only [φ,wr,wa]
    rw [wallZero,wallZero]
    linarith only [low]
  · intro t z x y ht edge
    have top: t≤B:=(abs_le.mp ht).2
    have z0:=nonneg c_r cr.le z
    have x0:=nonneg c_θ cθ.le x
    have y0:=nonneg c_θ cθ.le y
    dsimp only [φ,wr,wa]
    rcases edge with ez|ex|ey
    · linarith only [top,up c_r cr z ez,x0,y0]
    · linarith only [top,up c_θ cθ x ex,z0,y0]
    · linarith only [top,up c_θ cθ y ey,z0,x0]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_actual_old_wall_uses_independent_radial_and_angular_widths_and_has_zero_physical_spatial_slope_at_its_center
