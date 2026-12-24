import C30RTod5TheActualFixedAlphaExtremeTimeColumnIsTheOldMaterialTimeMinusItsTrueScaledAngularDriftR3
import C30RTod5TheSameActualExtremeGaussianDilationCarriesItsOriginalUnscaledTimelikeLineWithTheExactResquaredRadiusR3

namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic Tod3.StationaryTransform
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
variable {M C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]

/-- The true physical Lorentz square after going to fixed alpha is still
the original, unscaled time-minus-drift square in its physical units.
The inverse scaling of the vector precisely cancels both powers of
the positive physical radius. -/
theorem c30rTod5_the_genuine_fixed_alpha_cylindrical_time_axis_pays_the_same_original_physical_timelike_square
    (g:MetricField M)(J:ℝ→ℝ×C→M)(Γ:C→ℝ)(W:∀y:C,TangentSpace I₂ y)(Φ:C×ℝ→C)
    (i:C)(F:ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ Φ)
    (zero:∀y,Φ (y,0)=y)(add:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (flow:∀y,IsMIntegralCurve (fun t=>Φ (y,t)) W)
    (ε m:ℝ)(ep:0<ε)(mp:0<m)(z:E)(rp:0<axisRead 1 z):
    let a:=chartAt Ω i
    let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange a Φ (-1)
    let b:=Φ (a.symm (c30rTod5CanonicalTravelSlots z).2.2,-((c30rTod5CanonicalTravelSlots z).2.1 * (c30rTod5CanonicalTravelSlots z).1))
    let w:Ω:=mfderiv I₂ I₂ a b (W b)
    let x:=axisRead 1 z
    let D:=c30rTod5ActualExtremeWrittenDilation ε
    let Xε:=originalChargedScaledCorotatingEvent J i Γ Φ ε
    let X₁:=originalChargedScaledCorotatingEvent J i Γ Φ 1
    let q:=D (Ψ z)
    let v:=mfderiv NativeSpaceTimeModel STModel X₁ q (originalSharpExtremeTimeMinusDriftTangent (ε*x) w)
    z∈c30rTod5OriginalFixedAlphaCoordinateRoom a Φ (-1) →
    g (X₁ q) v v≤ -m*(ε*x)^2 →
    restMassActualNativeSpacetimeTensorPull (Xε∘Ψ) g z 0 0 ≤ -m*x^2 :=by
  intro a Ψ b w x D Xε X₁ q v hz old
  have as:ContMDiffOn I₂ I₂ ∞ a a.source:=contMDiffOn_chart (I:=I₂) (n:=∞) (x:=i)
  have bs:ContMDiffOn I₂ I₂ ∞ a.symm a.target:=contMDiffOn_chart_symm (I:=I₂) (n:=∞) (x:=i)
  obtain ⟨op,_,sm,_,_,axes,_⟩:=
    c30rTod5_the_actual_extreme_fixed_alpha_rechart_is_smooth_with_its_true_inverse_and_keeps_the_original_time_and_radius
      a Φ (-1) F as bs zero add
  have Ψs:DifferentiableAt ℝ Ψ z:=(sm.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)
  have ay:b∈a.source:=by
    simpa only [b,neg_one_mul] using hz.2
  have vel:fderiv ℝ Ψ z (eAxis 0)=originalSharpExtremeTimeMinusDriftTangent x w:=
    c30rTod5_the_real_fixed_alpha_extreme_time_column_has_exactly_its_original_scaled_corotating_tangent
      a Φ W as zero add flow z ay Ψs
  have rx:axisRead 1 (Ψ z)=x:=(axes z).2
  let u:=originalSharpExtremeTimeMinusDriftTangent x w
  let U:=mfderiv NativeSpaceTimeModel STModel Xε (Ψ z) u
  have strict:g (Xε (Ψ z)) U U≤ -m*x^2:=by
    have P:0<axisRead 1 (Ψ z):=rx.symm ▸ rp
    have out:=c30rTod5_the_same_true_charged_gaussian_at_each_positive_scale_pays_the_original_time_minus_drift_timelike_square
      g J Γ Φ i ε m ep mp (Ψ z) w P
    have exactcost:g (X₁ q)
        (mfderiv NativeSpaceTimeModel STModel X₁ q (originalSharpExtremeTimeMinusDriftTangent (ε*axisRead 1 (Ψ z)) w))
        (mfderiv NativeSpaceTimeModel STModel X₁ q (originalSharpExtremeTimeMinusDriftTangent (ε*axisRead 1 (Ψ z)) w))
        ≤ -m*(ε*axisRead 1 (Ψ z))^2 :=by
      simp only [rx]
      exact old
    simpa only [u,U,rx] using (out exactcost).2
  have Xd:MDifferentiableAt NativeSpaceTimeModel STModel Xε (Ψ z):=by
    by_contra hn
    have h:U=0:=by
      change mfderiv NativeSpaceTimeModel STModel Xε (Ψ z) u=0
      rw [mfderiv_zero_of_not_mdifferentiableAt hn]
      rfl
    rw [h] at strict
    simp only [map_zero] at strict
    exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr mp) (sq_pos_of_pos rp)).not_ge strict
  have hm:HasMFDerivAt NativeSpaceTimeModel NativeSpaceTimeModel Ψ z (fderiv ℝ Ψ z):=
    Ψs.hasFDerivAt.hasMFDerivAt
  have der:mfderiv NativeSpaceTimeModel STModel (Xε∘Ψ) z (eAxis 0)=U:=by
    have cc:HasMFDerivAt NativeSpaceTimeModel STModel (Xε∘Ψ) z
        ((mfderiv NativeSpaceTimeModel STModel Xε (Ψ z)).comp (fderiv ℝ Ψ z)):=
      Xd.hasMFDerivAt.comp z hm
    calc
       _=mfderiv NativeSpaceTimeModel STModel Xε (Ψ z) (fderiv ℝ Ψ z (eAxis 0)):=
         congrArg (fun L:E→L[ℝ]E=>L (eAxis 0)) cc.mfderiv
       _=U:=congrArg (fun a:E=>mfderiv NativeSpaceTimeModel STModel Xε (Ψ z) a) vel
  change g (Xε (Ψ z)) (mfderiv NativeSpaceTimeModel STModel (Xε∘Ψ) z (eAxis 0))
       (mfderiv NativeSpaceTimeModel STModel (Xε∘Ψ) z (eAxis 0))≤ -m*x^2
  exact (congrArg (fun a:E=>g (Xε (Ψ z)) a a) der).le.trans strict

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_genuine_fixed_alpha_cylindrical_time_axis_pays_the_same_original_physical_timelike_square
