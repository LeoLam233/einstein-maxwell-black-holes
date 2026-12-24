import C30RSeat03ClosedSharpFamily
open Set Filter Function Metric Matrix
open scoped BigOperators Topology ContDiff Matrix
namespace EMClassification.Tod4
noncomputable section

/-- The scaled event with the moving *physical* angular centre, zero angular
offset, unchanged time, and normalized radius r. -/
def c30rTrueBarrierEvent (t r:ℝ):SpaceTimeModel:=t • eAxis 0 + r • eAxis 1

theorem c30r_true_barrier_event_time_radius_and_angular_foot (t r:ℝ):
    c30rTrueBarrierEvent t r 0=t ∧ c30rTrueBarrierEvent t r 1=r ∧
      c30rTrueBarrierEvent t r 2=0 ∧ c30rTrueBarrierEvent t r 3=0:=by
  simp [c30rTrueBarrierEvent,eAxis,EuclideanSpace.single_apply]

/-- A compact normalized event set is chosen *from* just the fixed rim
height range. Both unscaled graphs t=B±L(ρ₀^p−ρ^p) automatically lie in it
at every small ρ=er. This is not a new compactness premise on graph events. -/
theorem c30r_every_actual_nondegenerate_barrier_sheet_with_a_fixed_rim_height_range_stays_in_one_compact_event_set
    (Q L ρ₀ p:ℝ)(q:0≤Q)(l:0<L)(r0:0<ρ₀)(pp:0<p):
    ∃ Z:Set SpaceTimeModel,IsCompact Z ∧ (∀z∈Z,z 1∈Icc (1/2:ℝ) 2) ∧
      ∀ B:ℝ,|B|≤Q → ∀ e:ℝ,0<e → e≤1 → ∀ r∈Icc (1/2:ℝ) 2,
        c30rTrueBarrierEvent (c30rRindlerBarrier B L ρ₀ p (e*r)) r∈Z ∧
        c30rTrueBarrierEvent (c30rRindlerBarrier B (-L) ρ₀ p (e*r)) r∈Z:=by
  let T:=Q+L*(ρ₀^p+(2:ℝ)^p)
  let F:=fun x:ℝ×ℝ=>c30rTrueBarrierEvent x.1 x.2
  let V:=Icc (-T) T ×ˢ Icc (1/2:ℝ) 2
  let Z:=F '' V
  have cont:Continuous F:=(continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  refine ⟨Z,(isCompact_Icc.prod isCompact_Icc).image cont,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    change c30rTrueBarrierEvent x.1 x.2 1∈Icc (1/2:ℝ) 2
    rw [(c30r_true_barrier_event_time_radius_and_angular_foot _ _).2.1];exact hx.2
  · intro B hB e ep e1 r hr
    have rr:0<r:=(by norm_num:(0:ℝ)<1/2).trans_le hr.1
    have er: e*r≤2:=(mul_le_of_le_one_left rr.le e1).trans hr.2
    have po:=Real.rpow_nonneg (mul_nonneg ep.le rr.le) p
    have pw:=Real.rpow_le_rpow (mul_nonneg ep.le rr.le) er pp.le
    have srv:|ρ₀^p-(e*r)^p|≤ρ₀^p+(2:ℝ)^p:=by
      calc
        _≤|ρ₀^p|+|(e*r)^p|:=abs_sub _ _
        _≤_:=by rw [abs_of_nonneg (Real.rpow_nonneg r0.le _),abs_of_nonneg po];linarith only [pw]
    have both (a:ℝ)(la:|a|=L):c30rTrueBarrierEvent (c30rRindlerBarrier B a ρ₀ p (e*r)) r∈Z:=by
      have ab:|c30rRindlerBarrier B a ρ₀ p (e*r)|≤T:=by
        calc
          _≤|B|+|a*(ρ₀^p-(e*r)^p)|:=abs_add_le _ _
          _≤_:=by rw [abs_mul,la];exact add_le_add hB (mul_le_mul_of_nonneg_left srv l.le)
      exact ⟨(c30rRindlerBarrier B a ρ₀ p (e*r),r),⟨abs_le.mp ab,hr⟩,rfl⟩
    exact ⟨both L (abs_of_pos l),both (-L) (by simp [abs_of_pos l])⟩

/-- The radial slope in the four-divergence computation is precisely the
true derivative of the frozen paper's physical profile after radial pullback. -/
theorem c30r_normalized_true_barrier_derivative_is_exactly_the_native_four_slope
    (B L ρ₀ p e r:ℝ)(e0:0<e)(rp:0<r)(z:SpaceTimeModel)(zr:z 1=r):
    deriv (fun x:ℝ=>c30rRindlerBarrier B L ρ₀ p (e*x)) r=
      c30rCornerNativeSlope L p (e^p) z 0:=by
  have h:=(((hasDerivAt_const (e*r) (ρ₀^p)).sub
    (Real.hasDerivAt_rpow_const (p:=p) (x:=e*r) (Or.inl (mul_pos e0 rp).ne'))).const_mul L).const_add B
  have c:=h.comp r ((hasDerivAt_id' r).const_mul e)
  have same:e^(p-1)*e=e^p:=by
    calc
      _=e^(p-1)*e^(1:ℝ):=by rw [Real.rpow_one]
      _=e^p:=by rw [←Real.rpow_add e0];congr 1;ring
  have de:deriv (fun x:ℝ=>c30rRindlerBarrier B L ρ₀ p (e*x)) r=L*(0-p*(e*r)^(p-1))*(e*1):=by
    simpa only [Function.comp_def,c30rRindlerBarrier,Pi.sub_apply] using c.deriv
  rw [de]
  simp only [c30rCornerNativeSlope,c30rRindlerRadialSlope,c30rCornerParamSlope,if_pos rfl,zr,Real.mul_rpow e0.le rp.le]
  rw [←same];ring_nf <;> simp
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_every_actual_nondegenerate_barrier_sheet_with_a_fixed_rim_height_range_stays_in_one_compact_event_set
#print axioms EMClassification.Tod4.c30r_normalized_true_barrier_derivative_is_exactly_the_native_four_slope
