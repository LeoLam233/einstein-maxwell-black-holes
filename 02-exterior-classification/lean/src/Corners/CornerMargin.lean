import C30RSeat03CornerFlux

open Set Filter Function Matrix
open scoped Topology BigOperators Matrix
namespace EMClassification.Tod4
noncomputable section

/-- Frozen §7.6 upper barrier; additive height and the remote reference radius
are retained in the actual profile, even though the flux is invariant under a shift. -/
def c30rRindlerBarrier (B L ρ₀ p : ℝ) (r : ℝ) : ℝ := B+L*(ρ₀^p-r^p)

theorem c30r_Rindler_barrier_derivative (B L ρ₀ p r : ℝ) (r0 : 0<r) :
    deriv (c30rRindlerBarrier B L ρ₀ p) r= -(L*p)*r^(p-1) := by
  have h := (((hasDerivAt_const r (ρ₀^p)).sub
    (Real.hasDerivAt_rpow_const (p:=p) (x:=r) (Or.inl r0.ne'))).const_mul L).const_add B
  change deriv (c30rRindlerBarrier B L ρ₀ p) r=_
  convert h.deriv using 1 <;> first | rfl | ring

theorem c30r_Rindler_slope_and_spacelike_factor (κ L p r : ℝ) (r0 : 0<r) :
    r*r^(p-1)=r^p ∧ r*r^p=r^(p+1) ∧ (r^p)^2=r^(2*p) := by
  have u : r^(p-1+1)=r^(p-1)*r^(1:ℝ) := Real.rpow_add r0 _ _
  have v : r^(p+1)=r^p*r^(1:ℝ) := Real.rpow_add r0 _ _
  have w : (r^p)^2=r^(2*p) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul r0.le]
    congr 1 <;> norm_num <;> ring
  exact ⟨by simpa only [sub_add_cancel,Real.rpow_one,mul_comm] using u.symm,
    by simpa only [Real.rpow_one,mul_comm] using v.symm,w⟩

/-- Same collar along the actual radial ray, same covariant matrix, actual coordinate
volume and the native signed flux of the derivative of b. No scalar A or d is supplied.
The normalized radial divergence has the true negative order ρ^(p−1). -/
theorem c30r_Rindler_true_radial_model_has_the_original_strict_pressure_margin
    (G : Cov2) (X : ℝ→SpaceTimeModel) (C κ ρ B L ρ₀ p : ℝ) (h : Matrix (Fin 2) (Fin 2) ℝ)
    (c : 0<C) (k : 0<κ) (r : 0<ρ) (hn : 0<h.det) (L0 : 0<L) (p0 : 0<p)
    (model : ∀ᶠ t in 𝓝 ρ,G (X t)=c30rRindlerCov C κ t h)
    (sp : 0<1-(κ*L*p)^2*ρ^(2*p)) :
    let b := c30rRindlerBarrier B L ρ₀ p
    let J := fun t => stationaryGraphSpatialFlux G (c30rRindlerRadialSlope (deriv b t)) (X t) 0
    deriv J ρ / chartVolumeDensity G (X ρ) ≤
      -(κ*L*p*(p+1))*ρ^(p-1)/Real.sqrt C := by
  intro b J
  let A := (Real.sqrt C*Real.sqrt h.det)*κ^2
  have a0 : 0<A := by dsimp only [A]; positivity
  have csp : ContinuousAt (fun t:ℝ => 1-(κ*L*p)^2*t^(2*p)) ρ :=
    continuousAt_const.sub (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl r.ne')))
  have openSp := csp.eventually (lt_mem_nhds sp)
  have E : J=ᶠ[𝓝 ρ] graphBarrierModelFlux (A*L*p) ((κ*L*p)^2) (p+1) (2*p) := by
    filter_upwards [model,Ioi_mem_nhds r,openSp] with t M t0 S
    change 0<t at t0
    obtain ⟨u,v,w⟩ := c30r_Rindler_slope_and_spacelike_factor κ L p t t0
    have b' : deriv b t= -(L*p)*t^(p-1) := c30r_Rindler_barrier_derivative B L ρ₀ p t t0
    have eq : (κ*t*(deriv b t))^2=(κ*L*p)^2*t^(2*p) := by
      rw [b',←w,show κ*t*(-(L*p)*t^(p-1))= -(κ*L*p)*(t*t^(p-1)) by ring,u]; ring
    have out := (c30r_Rindler_real_four_metric_pays_density_pressure_and_all_three_true_flux_rows
      G (X t) C κ t (deriv b t) h c k t0 hn M (eq ▸ S)).2.2 0
    change stationaryGraphSpatialFlux G (c30rRindlerRadialSlope (deriv b t)) (X t) 0=_
    rw [out,if_pos rfl,eq,b']
    unfold graphBarrierModelFlux
    congr 1
    change _= -(A*L*p)*t^(p+1)
    rw [←v,←u]
    dsimp only [A]; ring
  have S₀ : 0 < 1-(κ*ρ*(deriv b ρ))^2 := by
    obtain ⟨u,_,w⟩ := c30r_Rindler_slope_and_spacelike_factor κ L p ρ r
    rw [show deriv b ρ= -(L*p)*ρ^(p-1) from c30r_Rindler_barrier_derivative B L ρ₀ p ρ r,
      show κ*ρ*(-(L*p)*ρ^(p-1))= -(κ*L*p)*(ρ*ρ^(p-1)) by ring,u,mul_pow,neg_sq,w]
    exact sp
  have den := (c30r_Rindler_real_four_metric_pays_density_pressure_and_all_three_true_flux_rows
    G (X ρ) C κ ρ (deriv b ρ) h c k r hn (mem_of_mem_nhds (s:={t : ℝ | G (X t)=c30rRindlerCov C κ t h}) model) S₀).1
  rw [den,E.deriv_eq]
  apply (div_le_iff₀ (by positivity : 0<C*κ*ρ*Real.sqrt h.det)).mpr
  apply (nondegenerateGraphBarrierModelFlux_neg A κ L p ρ a0.le L0.le p0 r sp).trans_eq
  have u := (c30r_Rindler_slope_and_spacelike_factor κ L p ρ r).1
  rw [←u]
  dsimp only [A]
  have sr : (Real.sqrt C)^2=C := Real.sq_sqrt c.le
  field_simp [(Real.sqrt_pos.mpr c).ne']
  nlinarith only [sr]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_Rindler_true_radial_model_has_the_original_strict_pressure_margin
