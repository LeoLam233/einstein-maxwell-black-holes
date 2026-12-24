import C30RTod5TheOriginalExtremeEndInItsActualUnitRatioTravelFrameHasOneUniformFourColumnErrorToItsOwnCylindricalCapR4
import C30RTod5TheActualExtremeStationarySwitchUsesTheExactOldCorotatingFourColumnsInItsInstalledCylindricalTravelFrame
import C30RTod5TheFixedNativeChargedCylinderPaysTheTimelikeActualInstalledDegenerateSwitchOnBothSignedPagesAtEveryLateCutR2

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix Metric ContinuousLinearMap C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M U I J:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace U][ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ U][Fintype I]
  {H:ClassificationInput (M:=M) (S:=U)}{τ:ℝ}

/-- The same extreme angular room and full scaled Gram price select
the width before any cofinal filling is used. For either page, the
positive-side stationary product germ and the literal inherited
drift turn it into the negative time-one vector of the actually
installed ADM cutoff, not the convex mixture of raw Lorentz forms. -/
theorem c30rTod5_the_actual_extreme_switch_from_the_same_original_unit_ratio_estimate_uses_one_positive_precut_width
    (B:Set Ω)(BC:IsCompact B)(Γ:Ω→ℝ)(γ:Ω→Ω→L[ℝ]Ω→L[ℝ]ℝ)
    (Γc:ContinuousOn Γ B)(γc:ContinuousOn γ B)(Γp:∀y∈B,0<Γ y)
    (γs:∀y∈B,∀u v,γ y u v=γ y v u)(γp:∀y∈B,∀u,u≠0→0<γ y u u)
    (X:ℝ→E→M)(W₀:Ω→Ω)(η C₀:ℝ)(ηp:0<η)(Cp:0<C₀)
    (price:∀r∈Ioo (0:ℝ) η,∀σ:ℝ,σ^2=1→∀θ∈B,
      let z:=c30rTod5CanonicalTravelSlots.symm (0,1,θ)
      let g:=restMassActualNativeSpacetimeTensorPull (X r) H.g
      let C₁:=c30rTod5OriginalExtremeCoframeLeg σ (W₀ θ)
      dist (fun i j:Ix4=>chartB g z (C₁ (eAxis i)) (C₁ (eAxis j)))
        (c30rTod5NormalizedOriginalExtremeCapFourMatrix (Γ θ) (γ θ))≤C₀*r):
    ∃w>0,∀{K:Set (C30RBase H)}{d:K→ℝ}
      {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) J Ω}
      {L:(ℝ×Ω)≃L[ℝ]SpaceModel}{R:C30RTod5ActualSameTruncationShellRoster A L I}{S₀:Set ℝ}
      (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
      (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₀)
      (P:C30RTod5OriginalAngularCapSeed R S₀),
      (∀j,W.model j=P.producesIntrinsicCaps.writtenModel j)→
      ∀(old:Bool×C30RBase H)(terminal j:J)(p:Bool×C30RBase H)(x:ActualFillingDouble d)
        (θ:Ω)(b dr sign σ:ℝ)(rad:ℝ→ℝ)(move:ℝ×Ω→Ω)(DP:(ℝ×Ω)→L[ℝ]Ω)(V:E→M),
      let C:=A.closedWrittenDoubleCover.repackNative L
      let source:=(W.physicalRoomBook old terminal).physicalFilling
      let y:=(C.chart (.inr j)) x
      let F:=P.producesIntrinsicCaps
      let i:=R.label j
      let r:=c30rTod5ActualRoundedRadiusOfExistingCap P j y
      let z:=actualAxisRepack.symm (0,L (b,θ))
      let a:=c30rTod5CanonicalTravelSlots.symm (0,1,θ)
      (x∈source.room (.switch j p)) → (θ∈B) → (r∈Ioo 0 w) → y=L (b,θ) →
      P.kind i=.degenerate → P.timeUnits i=1 →
      P.Γ j (1,(L.symm y).2)=Γ θ→P.γ j (1,(L.symm y).2)=γ θ→
      sign^2=1 → σ^2=1 → dr⁻¹=sign*P.gapUnits i → rad b=r → HasDerivAt rad dr b →
      HasFDerivAt move DP (0,θ)→(∀ᶠ z₀ in 𝓝 θ,move (0,z₀)=z₀)→
      DP (1,0)+(σ*r) • W₀ θ=F.drift j (1,y)→
      (V=ᶠ[𝓝 z] (X r∘c30rTod5LiteralExtremeSwitchScaledChart L σ r rad move)) →
      MDifferentiableAt STModel STModel (X r) a→
      source.G (.switch j p) 1 y=restMassActualNativeSpacetimeTensorPull V H.g z→
      let u:=actualAxisRepack.symm ((1:ℝ),L (0,-F.drift j (1,y)))
      actualFillingPair4 ((W.actualWholePhysicalFill old terminal).actualTensor 1 (.inr j) y) u u<0:=by
  have mC:ContinuousOn (fun θ=>c30rTod5NormalizedOriginalExtremeCapFourMatrix (Γ θ) (γ θ)) B:=by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    have cc(a b:Ω):ContinuousOn (fun z=>γ z a b) B:=
      ((ContinuousLinearMap.apply ℝ ℝ b).continuous.comp ((ContinuousLinearMap.apply ℝ (Ω→L[ℝ]ℝ) a).continuous)).comp_continuousOn γc
    fin_cases i <;> fin_cases j <;> simp [c30rTod5NormalizedOriginalExtremeCapFourMatrix] <;>
      first | exact continuousOn_const | exact Γc | exact Γc.neg | apply cc
  have mn:∀θ∈B,let g:=c30rTod5NormalizedOriginalExtremeCapFourMatrix (Γ θ) (γ θ);g.det<0 ∧ (g⁻¹) 0 0<0:=by
    intro θ θB G
    obtain ⟨a,b⟩:=c30rTod5_the_actual_compensated_cylinder_has_its_true_negative_determinant_and_exact_inverse_clock
      (Γ θ) (Γp θ θB) (γ θ) (γs θ θB) (γp θ θB)
    exact ⟨a,b.trans_lt (neg_lt_zero.mpr (inv_pos.mpr (Γp θ θB)))⟩
  obtain ⟨δ,dp,sw⟩:=c30rTod5_the_literal_fixed_extreme_cap_pays_the_timelike_interpolation_on_both_original_signed_copies
    (H:=H) (τ:=τ) (I:=I) (J:=J) B BC Γ γ γs mC mn
  let w:=min η (δ/C₀)
  refine ⟨w,lt_min ηp (div_pos dp Cp),?_⟩
  intro K d A L R S₀ N Qe W P install old terminal j p x θ b dr sign σ rad move DP V C source y F i r z a xs θB rp yr kind tu screenΓ screenγ sg σg drRead rr rd pd pz rot eq xd raw u
  have dr0:dr≠0:=by
    have sign0:sign≠0:=by intro z;rw [z] at sg;norm_num at sg
    have n:dr⁻¹≠0:=drRead.symm ▸ mul_ne_zero sign0 (P.gapUnitsPos i).ne'
    exact fun h=>n (by simp [h])
  have rt:C₀*r<δ:=by
    have h: r*C₀<δ:=(lt_div_iff₀ Cp).mp (rp.2.trans_le (min_le_right _ _))
    simpa only [mul_comm] using h
  have fit:= (price r ⟨rp.1,rp.2.trans_le (min_le_left _ _)⟩ σ σg θ θB).trans_lt rt
  have exactPrice:=c30rTod5_the_same_extreme_stationary_writer_reads_the_full_native_metric_in_its_actual_compensated_cylindrical_travel_frame
    H.g L σ r b dr rp.1 dr0 rad rr rd θ (W₀ θ) move DP pd pz (X r) V eq xd
  refine sw N Qe W P install old terminal j p x θ xs θB rp.1 kind screenΓ screenγ sign sg ?_
  intro ha hb hc
  have sk:P.kind (R.label j)=.degenerate:=kind
  have time:P.timeUnits (R.label j)=1:=tu
  have Dr:dr⁻¹=sign*P.gapUnits (R.label j):=drRead
  have sameFrame (a b c:ℝ)(A:a≠0)(B:b≠0)(C:c≠0)(v:Ω)
      (aa:a=r⁻¹)(bb:b=dr⁻¹*r)(cc:c=1)(vv:v=DP (1,0)+(σ*r) • W₀ θ):
      c30rTod5PhysicalCapTravelFrame L a b c A B C v=
      c30rTod5PhysicalCapTravelFrame L r⁻¹ (dr⁻¹*r) 1 (inv_ne_zero rp.1.ne')
        (mul_ne_zero (inv_ne_zero dr0) rp.1.ne') one_ne_zero (DP (1,0)+(σ*r) • W₀ θ):=by
    subst a b c v
    rfl
  let J₀:=c30rTod5PhysicalCapTravelFrame L _ _ _ ha hb hc (F.drift j (1,y))
  change dist ((actualChartJacobian J₀ (0:E)).transpose*source.G (.switch j p) 1 y*actualChartJacobian J₀ (0:E))
    (c30rTod5NormalizedOriginalExtremeCapFourMatrix (Γ θ) (γ θ))<δ
  have mJ:J₀=c30rTod5PhysicalCapTravelFrame L r⁻¹ (dr⁻¹*r) 1 (inv_ne_zero rp.1.ne')
      (mul_ne_zero (inv_ne_zero dr0) rp.1.ne') one_ne_zero (DP (1,0)+(σ*r) • W₀ θ):=
    sameFrame _ _ _ ha hb hc _ (by simp only [sk,time,one_mul] <;> rfl)
      (by simp only [sk,Dr,mul_assoc] <;> rfl) (by simp only [sk]) rot.symm
  rw [mJ,raw,exactPrice]
  exact fit
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_extreme_switch_from_the_same_original_unit_ratio_estimate_uses_one_positive_precut_width
