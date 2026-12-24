import C30RTod5TheActualMixedStationaryChartAndItsSignedTravelCoframeReadTheVerySameFourOriginalRindlerColumnsR5

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "W" => (ℝ×ℝ×Ω)
local notation "E" => SpaceTimeModel

def c30rTod5LiteralExtremeSwitchScaledChart
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(σ r:ℝ)(rad:ℝ→ℝ)(P:ℝ×Ω→Ω)(v:E):E:=
  let a:=c30rTod5AbsoluteStationarySignedTravelSlots L v
  c30rTod5CanonicalTravelSlots.symm (σ*r*a.1,rad a.2.1/r,P (a.1,a.2.2))

/-- At the genuine physical scale r, the compensated time leg kills
the original stationary angular motion and leaves just the negative
drift that the charged corotating metric itself compensates. The
radial leg reads one literal ratio unit, on either signed page. -/
theorem c30rTod5_the_extreme_switch_scale_derivative_has_the_true_signed_time_the_literal_radius_and_the_same_moving_angle
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(σ r d dr:ℝ)(rp:0<r)(dn:dr≠0)
    (rad:ℝ→ℝ)(rr:rad d=r)(rs:HasDerivAt rad dr d)
    (θ W₀:Ω)(P:ℝ×Ω→Ω)(DP:(ℝ×Ω)→L[ℝ]Ω)
    (pd:HasFDerivAt P DP (0,θ))(pz:∀ᶠ y in 𝓝 θ,P (0,y)=y):
    let x:=actualAxisRepack.symm (0,L (d,θ))
    let F:=c30rTod5LiteralExtremeSwitchScaledChart L σ r rad P
    let Z:=DP (1,0)+(σ*r) • W₀
    let J:=c30rTod5PhysicalCapTravelFrame L r⁻¹ (dr⁻¹*r) 1
      (inv_ne_zero rp.ne') (mul_ne_zero (inv_ne_zero dn) rp.ne') one_ne_zero Z
    F x=c30rTod5CanonicalTravelSlots.symm (0,1,θ) ∧ DifferentiableAt ℝ F x ∧
      ∀ w:E,
      fderiv ℝ F x (J w)=c30rTod5CanonicalTravelSlots.symm
        (σ*w 0,w 1,(w 2,w 3) - (σ*w 0) • W₀) :=by
  intro x F Z J
  let R:=c30rTod5AbsoluteStationarySignedTravelSlots L
  let C:=c30rTod5CanonicalTravelSlots
  let t:W→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ (ℝ×Ω)
  let y:W→L[ℝ]Ω:=(ContinuousLinearMap.snd ℝ ℝ Ω).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Ω))
  let b:W→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ Ω).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Ω))
  let U:=t.prod y
  let D:W→L[ℝ]W:=((σ*r) • t).prod (((dr/r) • b).prod (DP.comp U))
  let f(v:W):W:=(σ*r*v.1,rad v.2.1/r,P (v.1,v.2.2))
  have rx:R x=(0,(d,θ)):=by
    change ((actualAxisRepack x).1,L.symm (actualAxisRepack x).2)=_
    unfold x
    rw [ContinuousLinearEquiv.apply_symm_apply,L.symm_apply_apply]
  have B₀:U (R x)=(0,θ):=by rw [rx];rfl
  have df:HasFDerivAt f D (R x):=by
    have hs:HasDerivAt rad dr (b (R x)):=by rw [rx];exact rs
    have T:HasFDerivAt (fun v:W=>σ*r*t v) ((σ*r) • t) (R x):=t.hasFDerivAt.const_smul (σ*r)
    have A₁:=hs.comp_hasFDerivAt (R x) b.hasFDerivAt
    have A₂:HasFDerivAt (fun v:W=>rad (b v)/r) ((dr/r) • b) (R x):=by
      have eq:(fun v:W=>rad (b v)/r)=r⁻¹ • (rad∘(b:W→ℝ)):=by
        funext v
        change rad (b v)/r=r⁻¹*rad (b v)
        rw [div_eq_mul_inv,mul_comm]
      rw [eq]
      simpa only [div_eq_mul_inv,mul_comm r⁻¹ dr,smul_smul] using A₁.const_smul r⁻¹
    have Par:HasFDerivAt P DP (U (R x)):=B₀.symm ▸ pd
    exact T.prodMk (A₂.prodMk (Par.comp (R x) U.hasFDerivAt))
  have der:HasFDerivAt F
      ((C.symm:W→L[ℝ]E).comp (D.comp (R:E→L[ℝ]W))) x:=
    (C.symm:W→L[ℝ]E).hasFDerivAt.comp x (df.comp x (R:E→L[ℝ]W).hasFDerivAt)
  have readY(a:Ω):DP (0,a)=a:=by
    let inc:Ω→L[ℝ]ℝ×Ω:=(0:Ω→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ Ω)
    have eq:inc θ=(0,θ):=rfl
    have da:= (eq.symm ▸ pd : HasFDerivAt P DP (inc θ)).comp θ inc.hasFDerivAt
    have idS:HasFDerivAt (P∘inc) (ContinuousLinearMap.id ℝ Ω) θ:=
      (hasFDerivAt_id θ).congr_of_eventuallyEq pz
    exact DFunLike.congr_fun (da.unique idS) a
  refine ⟨?_,der.differentiableAt,?_⟩
  · change C.symm (f (R x))=_
    rw [rx]
    change C.symm (σ*r*0,rad d/r,P (0,θ))=_
    rw [rr,div_self rp.ne',pz.self_of_nhds,mul_zero]
  intro w
  have qr:R (J w)=
      (r⁻¹*w 0,(dr⁻¹*r)*w 1,(w 2,w 3)-(r⁻¹*w 0) • Z):=by
    have form:=c30rTod5_actual_physical_compensated_frame_reads_the_four_literal_native_columns
      L r⁻¹ (dr⁻¹*r) 1 (inv_ne_zero rp.ne') (mul_ne_zero (inv_ne_zero dn) rp.ne') one_ne_zero Z w
    change ((actualAxisRepack (J w)).1,L.symm (actualAxisRepack (J w)).2)=_
    rw [show J w=_ from form,ContinuousLinearEquiv.apply_symm_apply,L.symm_apply_apply,one_smul]
  rw [der.fderiv]
  change C.symm (D (R (J w)))=_
  rw [qr]
  let m:=r⁻¹*w 0
  let u:Ω:=(w 2,w 3)-m • Z
  have aT:σ*r*m=σ*w 0:=by dsimp only [m];field_simp [rp.ne']
  have aB:(dr/r)*((dr⁻¹*r)*w 1)=w 1:=by field_simp [rp.ne',dn]
  have split: (m,u)=m • (1,0)+((0:ℝ),u):=by ext <;> simp
  have aZ:DP (m,u)=(w 2,w 3)-(σ*w 0) • W₀:=by
    rw [split,map_add,map_smul,readY u]
    change m • DP (1,0)+((w 2,w 3)-m • (DP (1,0)+(σ*r) • W₀))=_
    have h:m*(σ*r)=σ*w 0:=(mul_comm m _).trans aT
    rw [smul_add,smul_smul,h]
    abel
  change C.symm (σ*r*m,(dr/r)*((dr⁻¹*r)*w 1),DP (m,u))=_
  rw [aT,aB,aZ]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_extreme_switch_scale_derivative_has_the_true_signed_time_the_literal_radius_and_the_same_moving_angle
