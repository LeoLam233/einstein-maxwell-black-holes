import C30RTod5TheActualSignedMixedSwitchAutomaticallyHasItsOwnExactOpenSpacetimeTransitionWithoutSupplyingAChartGermR3
import C30RSeatEndsTheActualNormalizedAnnularMaterialWriterOfTheChargedEndIsExactlyItsOriginalScaledGaussianWriterInEveryGenuineReceivingChartAfterOneBoundedCorotatingPhaseR2

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open C30RSeatEnds Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S]
  [ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

/-- The original field estimates use the true charged co-rotating
writer, not an independent Gaussian time. Reading the actual
stationary product at a clock-zero orbit gives that identical
writer for any actual real clock, with the angular motion at that
clock in the old original angle. -/
theorem c30rTod5_the_actual_extreme_end_clock_reads_the_same_original_scaled_spacetime_at_every_real_time
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
    (N:RestActualOriginalPhysicalEndReceipt H τ)
    (e:OpenPartialHomeomorph (C30RBase H) (ℝ×C))
    (J:ℝ→ℝ×C→M)(Γ:C→ℝ)(Φ:C×ℝ→C)(P:StationaryFlow C)
    (σ l η:ℝ)
    (invP:∀t y,Γ (P.eval t y)=Γ y)
    (invΦ:∀t y,Γ (Φ (y,t))=Γ y)
    (comm:∀s t y,P.eval s (Φ (y,t))=Φ (P.eval s y,t))
    (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×C,∀t:ℝ,
      H.flow.eval t (J r v)=J r (v.1+σ*t,P.eval (σ*t) v.2))
    (event:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=
      J (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))
    (i:C)(ε:ℝ)(u:ℝ)(ur:0<ε*u)(t:ℝ)(y:C)(ys:P.eval (σ*t) y∈(chartAt Ω i).source)
    (sdeep:l< -Real.log (ε*u))
    (good:Γ y*(ε*u)∈Ioo (0:ℝ) η):
    let k:=(chartAt Ω i) (P.eval (σ*t) y)
    let p:=c30rTod5CanonicalTravelSlots.symm (σ*ε*t,u,k)
    (N.product (t,e.symm (-Real.log (ε*u),y))).val =
      originalChargedScaledCorotatingEvent J i Γ Φ ε p :=by
  intro k p
  let r:=ε*u
  let s:=-Real.log r
  have rr:Real.exp (-s)=r:=by dsimp only [s];rw [neg_neg,Real.exp_log ur]
  have rr':Real.exp s=1/r:=by dsimp only [s];rw [Real.exp_neg,Real.exp_log ur,one_div]
  have εn:ε≠0:=by intro hε;rw [hε,zero_mul] at ur;exact lt_irrefl _ ur
  have fp:originalLinearPhaseReading p=(σ*ε*t,u,k):=rfl
  unfold originalChargedScaledCorotatingEvent
  rw [fp]
  change (N.product (t,e.symm (s,y))).val=
    J (Γ (Φ ((chartAt Ω i).symm k,s))*r) (σ*ε*t/ε-1/r,Φ ((chartAt Ω i).symm k,s))
  rw [show (chartAt Ω i).symm k=P.eval (σ*t) y from (chartAt Ω i).left_inv ys]
  have cut:=event s sdeep y
  rw [rr,rr'] at cut
  rw [N.flow,cut,flight (Γ y*r) good]
  have tcalc:σ*ε*t/ε=σ*t:=by field_simp [εn]
  have gr:Γ (Φ (y,s))=Γ y:=invΦ _ _
  rw [tcalc,comm,invΦ,invP]
  congr 2
  ring

/-- A version ready for either signed side of a physical cut: its
normalized coordinate time, radial ratio and moved angular read
give the original writer on the whole positive open neighbourhood
where its same inverse is read. -/
theorem c30rTod5_the_true_extreme_scaling_of_one_stationary_room_needs_no_extra_spacetime_coordinate_identity
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
    (N:RestActualOriginalPhysicalEndReceipt H τ)
    (e:OpenPartialHomeomorph (C30RBase H) (ℝ×C))
    (J:ℝ→ℝ×C→M)(Γ:C→ℝ)(Φ:C×ℝ→C)(P:StationaryFlow C)
    (σ l η:ℝ)
    (invP:∀t y,Γ (P.eval t y)=Γ y)
    (invΦ:∀t y,Γ (Φ (y,t))=Γ y)
    (comm:∀s t y,P.eval s (Φ (y,t))=Φ (P.eval s y,t))
    (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×C,∀t:ℝ,
      H.flow.eval t (J r v)=J r (v.1+σ*t,P.eval (σ*t) v.2))
    (event:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=
      J (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))
    (i:C)(ε:ℝ)(ep:ε≠0)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(rad:ℝ→ℝ)(Y:Ω→C)
    (q:SpaceModel→C30RBase H)(x:E) :
    let R:=c30rTod5AbsoluteStationarySignedTravelSlots L
    let F(z:E):E:=let a:=R z
      c30rTod5CanonicalTravelSlots.symm (σ*ε*a.1,rad a.2.1/ε,(chartAt Ω i) (P.eval (σ*a.1) (Y a.2.2)))
    let V(z:E):M:=(N.product ((R z).1,q (actualAxisRepack z).2)).val
    (∀ᶠ z:E in 𝓝 x,
      let a:=R z
      let r:=rad a.2.1
      let y:=Y a.2.2
      0<r ∧ l< -Real.log r ∧ (P.eval (σ*a.1) y)∈(chartAt Ω i).source ∧
      Γ y*r∈Ioo (0:ℝ) η ∧ q (actualAxisRepack z).2=e.symm (-Real.log r,y))→
    V=ᶠ[𝓝 x] originalChargedScaledCorotatingEvent J i Γ Φ ε ∘ F :=by
  intro R F V W
  filter_upwards [W] with z Z
  let a:=R z
  let r:=rad a.2.1
  let y:=Y a.2.2
  obtain ⟨rp,depth,ys,good,Q⟩:=Z
  have eq:ε*(r/ε)=r:=mul_div_cancel₀ _ ep
  have h:=c30rTod5_the_actual_extreme_end_clock_reads_the_same_original_scaled_spacetime_at_every_real_time
    N e J Γ Φ P σ l η invP invΦ comm flight event i ε (r/ε) (eq.symm ▸ rp) a.1 y
  rw [eq] at h
  exact (by
    change (N.product (a.1,q (actualAxisRepack z).2)).val=originalChargedScaledCorotatingEvent J i Γ Φ ε (F z)
    rw [Q]
    exact h ys depth good)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_extreme_end_clock_reads_the_same_original_scaled_spacetime_at_every_real_time
#print axioms EMClassification.Tod4.c30rTod5_the_true_extreme_scaling_of_one_stationary_room_needs_no_extra_spacetime_coordinate_identity
