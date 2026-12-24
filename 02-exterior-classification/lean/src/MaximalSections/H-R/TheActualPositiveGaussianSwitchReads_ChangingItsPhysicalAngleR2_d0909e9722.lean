import C30RTod5TheActualExtremeEndSwitchUsesItsOwnScaledOriginalCorotatingTimeAndExactlyCancelsBothRealAngularDriftsR3

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "W" => (ℝ×ℝ×Ω)
local notation "E" => SpaceTimeModel

def c30rTod5LiteralOrdinaryPositiveGaussianSwitchChart
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(κ σ:ℝ)(rad:ℝ→ℝ)(P:ℝ×Ω→Ω)(v:E):E:=
  let a:=c30rTod5AbsoluteStationarySignedTravelSlots L v
  let ρ:=rad a.2.1
  c30rTod5CanonicalTravelSlots.symm (σ*a.1+Real.log (Real.sqrt (κ/2)*ρ)/κ,κ/2*ρ^2,P (a.1,a.2.2))

/-- This is the genuine ordinary Gaussian frame: the same time leg
with sign sigma divided by the actual Rindler radius, the compensated
Gaussian radial column, and an unchanged angular leg. -/
theorem c30rTod5_the_real_ordinary_positive_switch_writer_has_its_exact_compensated_native_gaussian_columns
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(κ σ r d dr:ℝ)(kp:0<κ)(rp:0<r)(dn:dr≠0)
    (rad:ℝ→ℝ)(rr:rad d=r)(rs:HasDerivAt rad dr d)
    (θ:Ω)(P:ℝ×Ω→Ω)(DP:(ℝ×Ω)→L[ℝ]Ω)
    (pd:HasFDerivAt P DP (0,θ))(pz:∀ᶠ y in 𝓝 θ,P (0,y)=y):
    let x:=actualAxisRepack.symm (0,L (d,θ))
    let F:=c30rTod5LiteralOrdinaryPositiveGaussianSwitchChart L κ σ rad P
    let J:=c30rTod5PhysicalCapTravelFrame L r⁻¹ dr⁻¹ 1
      (inv_ne_zero rp.ne') (inv_ne_zero dn) one_ne_zero (DP (1,0))
    F x=c30rTod5CanonicalTravelSlots.symm (Real.log (Real.sqrt (κ/2)*r)/κ,κ/2*r^2,θ) ∧
      DifferentiableAt ℝ F x ∧ ∀ w:E,
      fderiv ℝ F x (J w)=c30rTod5CanonicalTravelSlots.symm
        (σ/r*w 0+(κ*r)⁻¹*w 1,(κ*r)*w 1,(w 2,w 3)) :=by
  intro x F J
  let R:=c30rTod5AbsoluteStationarySignedTravelSlots L
  let C:=c30rTod5CanonicalTravelSlots
  let μ:=Real.sqrt (κ/2)
  have μp:0<μ:=Real.sqrt_pos.mpr (half_pos kp)
  let t:W→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ (ℝ×Ω)
  let y:W→L[ℝ]Ω:=(ContinuousLinearMap.snd ℝ ℝ Ω).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Ω))
  let b:W→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ Ω).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Ω))
  let U:=t.prod y
  let D:W→L[ℝ]W:=(σ • t+(dr/(κ*r)) • b).prod (((κ*r*dr) • b).prod (DP.comp U))
  let f(v:W):W:=(σ*v.1+Real.log (μ*rad v.2.1)/κ,κ/2*(rad v.2.1)^2,P (v.1,v.2.2))
  have rx:R x=(0,(d,θ)):=by
    change ((actualAxisRepack x).1,L.symm (actualAxisRepack x).2)=_
    unfold x
    rw [ContinuousLinearEquiv.apply_symm_apply,L.symm_apply_apply]
  have B₀:U (R x)=(0,θ):=by rw [rx];rfl
  have B₁:b (R x)=d:=by rw [rx];rfl
  have sa:HasDerivAt (fun u:ℝ=>Real.log (μ*rad u)/κ) (dr/(κ*r)) d:=by
    have a:=rs.const_mul μ
    have k:= (Real.hasDerivAt_log (show μ*rad d≠0 by rw [rr];exact (mul_pos μp rp).ne')).comp d a
    have D : ((μ*rad d)⁻¹*(μ*dr))/κ=dr/(κ*r):=by
      rw [rr]
      field_simp [μp.ne',rp.ne',kp.ne'] <;> ring
    simpa only [Function.comp_apply,D] using k.div_const κ
  have sb:HasDerivAt (fun u:ℝ=>κ/2*(rad u)^2) (κ*r*dr) d:=by
    convert (rs.pow 2).const_mul (κ/2) using 1
    rw [rr]
    ring
  have df:HasFDerivAt f D (R x):=by
    have h₁:HasDerivAt (fun u:ℝ=>Real.log (μ*rad u)/κ) (dr/(κ*r)) (b (R x)):=B₁.symm ▸ sa
    have h₂:HasDerivAt (fun u:ℝ=>κ/2*(rad u)^2) (κ*r*dr) (b (R x)):=B₁.symm ▸ sb
    have A₁:=h₁.comp_hasFDerivAt (R x) b.hasFDerivAt
    have A₂:=h₂.comp_hasFDerivAt (R x) b.hasFDerivAt
    have T:HasFDerivAt (fun v:W=>σ*t v) (σ • t) (R x):=t.hasFDerivAt.const_smul σ
    have Par:HasFDerivAt P DP (U (R x)):=B₀.symm ▸ pd
    exact (T.add A₁).prodMk (A₂.prodMk (Par.comp (R x) U.hasFDerivAt))
  have der:HasFDerivAt F
      ((C.symm:W→L[ℝ]E).comp (D.comp (R:E→L[ℝ]W))) x:=
    (C.symm:W→L[ℝ]E).hasFDerivAt.comp x (df.comp x (R:E→L[ℝ]W).hasFDerivAt)
  have readY(a:Ω):DP (0,a)=a:=by
    let inc:Ω→L[ℝ]ℝ×Ω:=(0:Ω→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ Ω)
    have eq:inc θ=(0,θ):=rfl
    have da:=(eq.symm ▸ pd : HasFDerivAt P DP (inc θ)).comp θ inc.hasFDerivAt
    have idS:HasFDerivAt (P∘inc) (ContinuousLinearMap.id ℝ Ω) θ:=
      (hasFDerivAt_id θ).congr_of_eventuallyEq pz
    exact DFunLike.congr_fun (da.unique idS) a
  refine ⟨?_,der.differentiableAt,?_⟩
  · change C.symm (f (R x))=_
    rw [rx]
    change C.symm (σ*0+Real.log (μ*rad d)/κ,κ/2*(rad d)^2,P (0,θ))=_
    rw [rr,pz.self_of_nhds,mul_zero,zero_add]
  intro w
  have qr:R (J w)=(r⁻¹*w 0,dr⁻¹*w 1,(w 2,w 3)-(r⁻¹*w 0) • DP (1,0)):=by
    have form:=c30rTod5_actual_physical_compensated_frame_reads_the_four_literal_native_columns
      L r⁻¹ dr⁻¹ 1 (inv_ne_zero rp.ne') (inv_ne_zero dn) one_ne_zero (DP (1,0)) w
    change ((actualAxisRepack (J w)).1,L.symm (actualAxisRepack (J w)).2)=_
    rw [show J w=_ from form,ContinuousLinearEquiv.apply_symm_apply,L.symm_apply_apply,one_smul]
  rw [der.fderiv]
  change C.symm (D (R (J w)))=_
  rw [qr]
  let m:=r⁻¹*w 0
  let a:Ω:=(w 2,w 3)-m • DP (1,0)
  have h₀:σ*m+dr/(κ*r)*(dr⁻¹*w 1)=σ/r*w 0+(κ*r)⁻¹*w 1:=by
    dsimp only [m]
    field_simp [kp.ne',rp.ne',dn] <;> ring
  have h₁:(κ*r*dr)*(dr⁻¹*w 1)=(κ*r)*w 1:=by field_simp [dn]
  have ha:(m,a)=m • (1,0)+((0:ℝ),a):=by ext <;> simp
  have h₂:DP (m,a)=(w 2,w 3):=by
    rw [ha,map_add,map_smul,readY a]
    change m • DP (1,0)+((w 2,w 3)-m • DP (1,0))=_
    abel
  change C.symm (σ*m+dr/(κ*r)*(dr⁻¹*w 1),(κ*r*dr)*(dr⁻¹*w 1),DP (m,a))=_
  rw [h₀,h₁,h₂]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_real_ordinary_positive_switch_writer_has_its_exact_compensated_native_gaussian_columns
