import C30RTod5TheActualOrdinaryPositiveGravityStationaryClockKeepsItsPreciseTwoNormalRatioAndItsOwnTrueBoostAtEveryRealTime
import C30RTod5TheActualPositiveGaussianSwitchReadsTheTrueSameTimeAndRadialColumnsWithoutChangingItsPhysicalAngleR2

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap C30RSeatEnds ClassificationInput WedgeEdge
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M] [TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

/-- On either signed ordinary switch page the true stationary
product is literally the earlier normalized Gaussian writer,
with the same positive radius, actual signed material time, and
original moving label. The equality is an open germ and hence
identifies the actual derivative of the original metric. -/
theorem c30rTod5_each_actual_ordinary_positive_switch_stationary_product_is_its_own_gaussian_writer_on_the_whole_positive_germ
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(e:OpenPartialHomeomorph (C30RBase H) (ℝ×C))
    (J:ℝ→ℝ×C→M)(P:StationaryFlow C)(PC:Continuous (fun q:ℝ×C=>P.eval q.1 q.2))
    (κ σ l η:ℝ)(kp:0<κ)
    (actual:∀r∈Ioo (0:ℝ) η,∀p:ℝ×C,∀t:ℝ,
      H.flow.eval t (J r p)=J r (p.1+σ*t,P.eval (σ*t) p.2))
    (event:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=
      J ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))
    (i:C)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)(rad:ℝ→ℝ)(q:SpaceModel→C30RBase H)
    (b:ℝ)(y:C)(ys:y∈(chartAt Ω i).source)(r:ℝ)(rb:rad b=r)(rC:ContinuousAt rad b)
    (rp:0<r)(small:(κ/2)*r^2<η)(deep:l< -Real.log r):
    let θ:=chartAt Ω i
    let x:=actualAxisRepack.symm (0,L (b,θ y))
    let R:=c30rTod5AbsoluteStationarySignedTravelSlots L
    let angle(t:ℝ×Ω):Ω:=θ (P.eval (σ*t.1) (θ.symm t.2))
    let F:=c30rTod5LiteralOrdinaryPositiveGaussianSwitchChart L κ σ rad angle
    let T(w:E):M:=(N.product ((R w).1,q (actualAxisRepack w).2)).val
    let X(w:E):M:=J (w 1) (w 0,θ.symm (w 2,w 3))
    (∀ᶠ z:E in 𝓝 x,q (actualAxisRepack z).2=e.symm (-Real.log (rad (R z).2.1),θ.symm (R z).2.2)) →
      T=ᶠ[𝓝 x] (X∘F):=by
  intro θ x R angle F T X qread
  have R₀:R x=(0,(b,θ y)):=by
    change ((actualAxisRepack x).1,L.symm (actualAxisRepack x).2)=_
    unfold x
    rw [ContinuousLinearEquiv.apply_symm_apply,L.symm_apply_apply]
  let v(z:E):ℝ:=rad (R z).2.1
  let t(z:E):ℝ:=(R z).1
  let a(z:E):Ω:=(R z).2.2
  let u(z:E):C:=θ.symm (a z)
  let m(z:E):C:=P.eval (σ*t z) (u z)
  have b₀:(R x).2.1=b:=congrArg (fun z:ℝ×ℝ×Ω=>z.2.1) R₀
  have v₀:v x=r:=by change rad (R x).2.1=_;rw [b₀,rb]
  have t₀:t x=0:=congrArg Prod.fst R₀
  have a₀:a x=θ y:=congrArg (fun z:ℝ×ℝ×Ω=>z.2.2) R₀
  have u₀:u x=y:=by change θ.symm (a x)=_;rw [a₀,θ.left_inv ys]
  have m₀:m x=y:=by change P.eval (σ*t x) (u x)=_;rw [t₀,u₀,mul_zero,P.zero]
  have hb:ContinuousAt rad ((R x).2.1):=by rw [b₀];exact rC
  have vc:ContinuousAt v x:=ContinuousAt.comp (g:=rad) (f:=fun z:E=>(R z).2.1) hb
    (continuous_fst.comp (continuous_snd.comp R.continuous)).continuousAt
  have tc:Continuous t:=continuous_fst.comp R.continuous
  have aa:Continuous a:=continuous_snd.comp (continuous_snd.comp R.continuous)
  have At:a x∈θ.target:=by rw [a₀];exact θ.map_source ys
  have uc:ContinuousAt u x:=(θ.continuousAt_symm At).comp aa.continuousAt
  have mc:ContinuousAt m x:=PC.continuousAt.comp ((continuousAt_const.mul tc.continuousAt).prodMk uc)
  let rs(z:E):ℝ:=κ/2*(v z)^2
  have rc:ContinuousAt rs x:=continuousAt_const.mul (vc.pow 2)
  have r₀:rs x=κ/2*r^2:=by dsimp only [rs];rw [v₀]
  have rh:rs x∈Ioo (0:ℝ) η:=by rw [r₀];exact ⟨mul_pos (half_pos kp) (sq_pos_of_pos rp),small⟩
  have upper:r<Real.exp (-l):=by
    apply (Real.log_lt_log_iff rp (Real.exp_pos (-l))).mp
    rw [Real.log_exp]
    linarith only [deep]
  have ms:m x∈θ.source:=by rw [m₀];exact ys
  filter_upwards [qread,vc (Ioi_mem_nhds (show 0<v x by rw [v₀];exact rp)),
    vc (Iio_mem_nhds (show v x<Real.exp (-l) by rw [v₀];exact upper)),
    rc ((isOpen_Ioo : IsOpen (Ioo (0:ℝ) η)).mem_nhds rh),mc (θ.open_source.mem_nhds ms)] with z qz zp zu zr zm
  let s:=-Real.log (v z)
  let μ:=Real.sqrt (κ/2)
  have d:l<s:=by
    have e:Real.log (v z)<Real.log (Real.exp (-l)):=(Real.log_lt_log_iff zp (Real.exp_pos (-l))).mpr zu
    rw [Real.log_exp] at e
    change l < -Real.log (v z)
    linarith only [e]
  have ee:Real.exp (-s)=v z:=by dsimp only [s];rw [neg_neg,Real.exp_log zp]
  have et:=event s d (u z)
  rw [ee] at et
  have sv: -((2*s-Real.log (κ/2))/(2*κ))=Real.log (μ*v z)/κ:=by
    dsimp only [s,μ]
    rw [Real.log_mul (Real.sqrt_pos.mpr (half_pos kp)).ne' (ne_of_gt zp),Real.log_sqrt (half_pos kp).le]
    field_simp [kp.ne'] <;> ring
  change (N.product (t z,q (actualAxisRepack z).2)).val=
    J (rs z) (σ*t z+Real.log (μ*v z)/κ,θ.symm (θ (m z)))
  rw [qz,N.flow,et,actual _ zr,θ.left_inv zm,sv,add_comm]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_each_actual_ordinary_positive_switch_stationary_product_is_its_own_gaussian_writer_on_the_whole_positive_germ
