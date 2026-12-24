import C30RTod5OneActualRetainedExtremeCompactSolutionBuildsItsSameWholeFixedAlphaHeightFromItsTrueMaterialClockAndPowerBoundR3
import C30RTod5EveryTrueFixedExtremeSphereUsesOneWholeOpenUncutDepthBufferInItsSameActualLatePositivePageR3

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace C30RSeatEnds
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₃" => (RModel.prod I₂)
variable {M S D C:Type*}[TopologicalSpace M][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  [TopologicalSpace D][T2Space D][ChartedSpace V D][IsManifold CutModel ∞ D]
  [TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C][CompactSpace C][PreconnectedSpace C][Nonempty C]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H


set_option maxHeartbeats 0 in
/-- Every actual root on the retained original page owns one smooth
fixed-alpha height on the *whole* buffered log strip. Hence the native
circle, its moved angular foot, and every local first-order observation
are evaluated on a single height, not on per-angle chosen solutions. -/
theorem c30rTod5_each_true_retained_extreme_compact_zero_gives_its_one_same_smooth_fixed_alpha_roof_in_the_buffer_of_every_earlier_fixed_comparison_sphere
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (A:ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A)
    (P₀:OpenPartialHomeomorph Q D)(s:ℝ)(base:D)(u:D→ᵇℝ)
    (solved:C30RTod5ActualNormalizedSharpZero F base s u)
    (inv:∀p,ContMDiffOn 𝓘(ℝ,V) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (lor:∀p y,y∈(A.chart p).target→∃L:E≃L[ℝ]E,∀v w,
      chartB ((F.nativeSharp s).metricAt 0 p) (actualAxisRepack.symm (0,y)) v w=graphMinkowskiPair (L v) (L w))
    (T:M→ℝ)(time:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (e:OpenPartialHomeomorph Q (ℝ×C))(b l η δ G₀:ℝ)(bd:Real.exp (-b)≤δ)
    (lb:l≤b)(Bpos:0≤b)(Gpos:0<G₀)(cut:δ*G₀≤η)
    (up:Bool)(J:ℝ→ℝ×C→M)(Γ:C→ℝ)(Φ:C×ℝ→C)(P:StationaryFlow C)
    (W:∀y:C,TangentSpace I₂ y)
    (ps:ContMDiff I₃ I₂ ∞ (fun u:ℝ×C=>P.eval u.1 u.2))
    (φs:ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ Φ)
    (φ0:∀y,Φ (y,0)=y)(φa:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (flowW:∀y,IsMIntegralCurve (fun t=>Φ (y,t)) W)
    (γ:∀y,0<Γ y ∧ Γ y≤G₀)
    (invP:∀t y,Γ (P.eval t y)=Γ y)(invΦ:∀t y,Γ (Φ (y,t))=Γ y)
    (comm:∀s t y,P.eval s (Φ (y,t))=Φ (P.eval s y,t))
    (ε:ℝ)(ep:0<ε)(near:5*ε<Real.exp (-b))
    (buffer:∀d∈c30rTod5TrueExtremeFixedScaleLogWindow ε,∀y:C,
      (d,y)∈e.target ∧ e.symm (d,y)∈P₀.source)
    (B:ℝ)(B0:0≤B):
    letI:=H.actualOrbitChartedSpace
    let depth:=c30rTod5TrueExtremeFixedScaleLogWindow ε
    let σ:=orientedStationaryTime up 1
    let U:=fun p:Q=>u (P₀ p)
    let r:=fun d:ℝ=>Real.exp (-d)
    let f:=fun z:ℝ×C=>σ*U (e.symm z)
    (∀r∈Ioo (0:ℝ) η,∀v:ℝ×C,∀t:ℝ,
      H.flow.eval t (J r v)=J r (v.1+σ*t,P.eval (σ*t) v.2))→
    (∀s>l,∀y,(N.product (0,e.symm (s,y))).val=J (Γ y*r s) (-Real.exp s,Φ (y,s)))→
    (∀r∈Ioo (0:ℝ) δ,∀t:ℝ,∀y:C,∃ i:C,y∈(chartAt Ω i).source ∧
      let q:=originalChargedNativePhaseVector (t,r,(chartAt Ω i) y)
      let X:=originalChargedScaledCorotatingEvent J i Γ Φ 1
      let w:=mfderiv I₂ I₂ (chartAt Ω i) y (W y)
      let v:=mfderiv NativeSpaceTimeModel STModel X q (originalSharpExtremeTimeMinusDriftTangent r w)
      c30rGlobalSharpTensor Qe s (X q) v v<0)→
    ContMDiffOn I₃ CutModel ∞ e.symm e.target→
    (∀p y,p∈P₀.source→y∈P₀.source→y∈(extChartAt CutModel p).source→
      let a:=extChartAt CutModel p
      P₀ y∈(A.chart (P₀ p)).source ∧ A.chart (P₀ p) (P₀ y)=a y ∧ ∀t:ℝ,
        (F.nativeSharp s).metricAt 0 (P₀ p) (actualAxisRepack.symm (t,a y))=
          c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,a y)))→
    (∀d∈depth,∀y:C,|U (e.symm (d,y))|≤B+17*(r d)^(-(1/2:ℝ)))→
    ∃h:ℝ×C→ℝ,ContMDiffOn I₃ RModel ∞ h (depth×ˢ(univ:Set C)) ∧
      EqOn (h∘(fun z:ℝ×C=>(z.1,Φ (P.eval (f z) z.2,r z.1*f z)))) f (depth×ˢ(univ:Set C)) ∧
      (∀d∈depth,∀α:C,h (d,α)=σ*U (e.symm (d,P.eval (-h (d,α)) (Φ (α,-(r d*h (d,α))))))) ∧
      (∀d∈depth,∀α:C,|h (d,α)|≤B+17*(r d)^(-(1/2:ℝ))) ∧
      (∀x∈Icc (1/4:ℝ) 4,-Real.log (ε*x)∈depth) ∧
      (∀y:C,let d:= -Real.log ε
        let v:=σ*U (e.symm (d,y))
        h (d,Φ (P.eval v y,ε*v))=v):=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro depth σ U r f flight event travel es native bound
  obtain ⟨depthOpen,ratio⟩:=
    c30rTod5_the_true_fixed_extreme_log_window_is_open_and_contains_the_entire_closed_ratio_window ε ep
  have lower:b< -Real.log (5*ε):=by
    have hh:=Real.log_lt_log (mul_pos (by norm_num : (0:ℝ)<5) ep) near
    rw [Real.log_exp] at hh
    linarith only [hh]
  have deep:depth⊆Ioi b:=fun d hd=>lower.trans hd.1
  have tar:depth×ˢ(univ:Set C)⊆e.target:=fun z hz=>(buffer z.1 hz.1 z.2).1
  have kept:e.symm '' (depth×ˢ(univ:Set C))⊆P₀.source:=by
    rintro _ ⟨z,hz,rfl⟩
    exact (buffer z.1 hz.1 z.2).2
  obtain ⟨h,hs,exactRechart,implicit,price⟩:=
    c30rTod5_the_retained_original_extreme_part_of_the_actual_normalized_compact_zero_has_its_own_smooth_whole_angle_fixed_alpha_roof_and_keeps_its_power_height
      N Qe A F P₀ s base u solved inv lor T time e b l η δ G₀ bd lb Bpos Gpos cut up J Γ Φ P W
      ps φs φ0 φa flowW γ invP invΦ comm depth depthOpen deep tar kept B B0 flight event travel es native bound
  have dc:-Real.log ε∈depth:=by
    simpa only [mul_one] using ratio 1 (by norm_num : (1:ℝ)∈Icc (1/4:ℝ) 4)
  have atScale:r (-Real.log ε)=ε:=by dsimp only [r];rw [neg_neg,Real.exp_log ep]
  refine ⟨h,hs,exactRechart,implicit,price,ratio,?_⟩
  intro y d v
  have g:=exactRechart (show (d,y)∈depth×ˢ(univ:Set C) from ⟨dc,mem_univ _⟩)
  change h (d,Φ (P.eval v y,r d*v))=v at g
  have scale:r d=ε:=atScale
  exact (congrArg (fun a:ℝ=>h (d,Φ (P.eval v y,a*v))) scale.symm).trans g

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_each_true_retained_extreme_compact_zero_gives_its_one_same_smooth_fixed_alpha_roof_in_the_buffer_of_every_earlier_fixed_comparison_sphere
