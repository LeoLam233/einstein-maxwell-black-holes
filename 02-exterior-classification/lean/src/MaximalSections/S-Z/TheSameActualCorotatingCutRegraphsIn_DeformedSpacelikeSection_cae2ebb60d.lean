import C30RTod5TheActualMovingExtremeVerticalAndItsContactOrientationGiveOneWholePhysicalFixedAlphaRecutOfTheSameOldOrFinalGraphR5

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open C30RSeatEnds Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "K" => (RModel.prod I₂)
variable {M S C:Type*}[TopologicalSpace M][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 [ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
 [TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]
 [CompactSpace C][PreconnectedSpace C][Nonempty C]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- For the same actual spacelike section the unscaled physical
vertical test is timelike at every true contact. The full original
material flight identifies this curve with the stationary product
before any recut is selected. A unit time slope at a contact is
then impossible; the compact angular maximum gives the correct
sign, yielding one smooth, depth-preserving recut. -/
theorem c30rTod5_the_actual_stationary_or_sharp_spacelike_section_of_one_extreme_rim_has_its_own_smooth_fixed_alpha_height_in_the_very_same_written_physical_metric
    (N:RestActualOriginalPhysicalEndReceipt H τ)(g:MetricField M)(T:M→ℝ)
    (time:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (k:OpenPartialHomeomorph Q (ℝ×C))(b δ:ℝ)(bd:Real.exp (-b)≤δ)
    (up:Bool)(P:ℝ→C→C)(J:ℝ→ℝ×C→M)(Γ:C→ℝ)(Φ:C×ℝ→C)(W:∀y:C,TangentSpace I₂ y)
    (Ps:ContMDiff K I₂ ∞ (fun z:ℝ×C=>P z.1 z.2))
    (Ws:ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ Φ)
    (P₀:∀y,P 0 y=y)(Pa:∀s t y,P (s+t) y=P s (P t y))
    (Φ₀:∀y,Φ (y,0)=y)(Φa:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (flowW:∀y,IsMIntegralCurve (fun t=>Φ (y,t)) W)
    (invariant:∀t y,Γ (Φ (y,t))=Γ y)
    (zero:∀d>b,∀θ:C,
      let p:=J (Γ θ*Real.exp (-d)) (-Real.exp d,Φ (θ,d))
      ∃h:p∈H.outside,k.symm (d,θ)=H.actualOrbitProjection ⟨p,h⟩ ∧ T p=0)
    (Vtarget:(Ioi b×ˢ(univ:Set C))⊆k.target)
    (field:∀r∈Ioo (0:ℝ) δ,∀t:ℝ,∀y:C,∃ i:C,y∈(chartAt Ω i).source ∧
      let q:=originalChargedNativePhaseVector (t,r,(chartAt Ω i) y)
      let X:=originalChargedScaledCorotatingEvent J i Γ Φ 1
      let w:=mfderiv I₂ I₂ (chartAt Ω i) y (W y)
      let v:=mfderiv NativeSpaceTimeModel STModel X q (originalSharpExtremeTimeMinusDriftTangent r w)
      g (X q) v v<0)
    (u:Q→ℝ)(B:ℝ)(B₀:0≤B):
    letI:=H.actualOrbitChartedSpace
    let V:Set (ℝ×C):=Ioi b×ˢuniv
    let G:=fun (r t:ℝ)(y:C)=>let a:=Φ (y,-Real.log r); J (Γ a*r) (t-1/r,a)
    let σ:=orientedStationaryTime up 1
    let U:=fun q:Q=>(N.product (u q,q)).val
    let r:=fun d:ℝ=>Real.exp (-d)
    let f:=fun z:ℝ×C=>σ*u (k.symm z)
    (∀r∈Ioo (0:ℝ) δ,∀t v θ,G r (t+orientedStationaryTime up v) (P (orientedStationaryTime up v) θ)=
      H.flow.eval v (G r t θ)) →
    ContMDiffOn K CutModel ∞ k.symm k.target→ContMDiff CutModel RModel ∞ u→
    (∀z∈V,|r z.1*u (k.symm z)|≤B)→
    (∀z∈V,∀w:TangentSpace CutModel (k.symm z),
      let q:=k.symm z
      let v:=mfderiv CutModel STModel U q w
      0≤g (U q) v v) →
    ∃h:ℝ×C→ℝ,ContMDiffOn K RModel ∞ h V ∧
      (∀z∈V,|r z.1*h z|≤B) ∧
      let A:=fun z:ℝ×C=>(z.1,Φ (P (f z) z.2,r z.1*f z))
      let R:=fun z:ℝ×C=>(z.1,P (-h z) (Φ (z.2,-(r z.1*h z))))
      EqOn (h∘A) f V ∧ EqOn (f∘R) h V := by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro V G σ U r f physical kS uS size spacelike
  have ss:σ*σ=1:=by cases up <;> norm_num [σ,orientedStationaryTime]
  have sA:|σ|=1:=by cases up <;> norm_num [σ,orientedStationaryTime]
  have readT(t:ℝ):σ*t=orientedStationaryTime up t:=by cases up <;> simp [σ,orientedStationaryTime]
  have fs:ContMDiffOn K RModel ∞ f V:=contMDiffOn_const.mul (uS.comp_contMDiffOn (kS.mono Vtarget))
  have small(z:ℝ×C)(Z:z∈V):|r z.1*f z|≤B:=by
    change |r z.1*(σ*u (k.symm z))|≤B
    rw [mul_comm σ,←mul_assoc,abs_mul,sA,mul_one]
    exact size z Z
  refine c30rTod5_the_actual_timelike_fixed_alpha_lines_and_the_same_spacelike_stationary_graph_make_its_own_normalized_smooth_recut
    b f P Φ Ps Ws P₀ Pa Φ₀ Φa B B₀ fs small ?_
  intro d D y
  let t₀:=f (d,y)
  let α:=Φ (P t₀ y,r d*t₀)
  let yfun:=fun t:ℝ=>P (-t) (Φ (α,-(r d*t)))
  let Z:=fun t:ℝ=>(d,yfun t)
  let q:=fun t:ℝ=>k.symm (Z t)
  have zV : ∀t,Z t∈V:=fun t=>⟨D,mem_univ _⟩
  have contact:yfun t₀=y:=by
    dsimp only [yfun,α]
    rw [←Φa,add_neg_cancel,Φ₀,←Pa,neg_add_cancel,P₀]
  have atq : q t₀=k.symm (d,y):=congrArg k.symm (congrArg (Prod.mk d) contact)
  have tContact:σ*u (q t₀)=t₀:=by rw [atq]
  have vS:ContMDiff RModel I₂ ∞ (fun t:ℝ=>Φ (α,-(r d*t))):=
    Ws.comp (contMDiff_const.prodMk (contMDiff_const.mul contMDiff_id).neg)
  have yS:ContMDiff RModel I₂ ∞ yfun:=Ps.comp (contMDiff_id.neg.prodMk vS)
  have zS:ContMDiff RModel K ∞ Z:=contMDiff_const.prodMk yS
  have qS:ContMDiff RModel CutModel ∞ q:=
    contMDiffOn_univ.mp (kS.comp zS.contMDiffOn (fun t _=>Vtarget (zV t)))
  have qD:MDifferentiableAt RModel CutModel q t₀:=qS.mdifferentiableAt (by simp)
  let h₀:=fun q:Q=>σ*u q
  have hS:ContMDiff RModel RModel ∞ (fun t:ℝ=>h₀ (q t)):=contMDiff_const.mul (uS.comp qS)
  have qW:DifferentiableAt ℝ (fun t:ℝ=>h₀ (q t)) t₀:=
    by
      have hC : ContDiff ℝ ∞ (fun t:ℝ=>h₀ (q t)):=contMDiff_iff_contDiff.mp hS
      exact hC.differentiable (by simp) t₀
  have dH:HasDerivAt (fun t:ℝ=>h₀ (q t)) (deriv (fun t:ℝ=>h₀ (q t)) t₀) t₀:=qW.hasDerivAt
  let L:=fun t:ℝ=>(N.product (σ*t,q t)).val
  let LC:=fun t:ℝ=>G (r d) t (Φ (α,-(r d*t)))
  have evt:L=LC:=by
    funext t
    dsimp only [L,q,Z,yfun,LC,r]
    rw [readT]
    exact (c30rTod5_every_real_fixed_alpha_test_line_has_its_exact_original_clock_and_material_event_before_choosing_any_height
      N T time k b δ bd up P J Γ Φ P₀ Pa invariant zero physical d D α t).2.2.1
  have Rpos:r d∈Ioo (0:ℝ) δ:=
    ⟨Real.exp_pos _,(Real.exp_lt_exp.mpr (neg_lt_neg D)).trans_le bd⟩
  obtain ⟨i,hi,m⟩:=field (r d) Rpos t₀ (Φ (α,-(r d*t₀)))
  have vel:=c30rTod5_the_unscaled_original_fixed_alpha_test_line_reads_the_actual_time_minus_radial_drift_column_at_every_true_time
    g J Γ Φ W Φ₀ Φa flowW i α (r d) t₀ hi m
  have neg:g (L t₀) (velocity L t₀) (velocity L t₀)<0:=by
    rw [evt]
    simpa only [LC,G] using vel.2.2.2
  have US:ContMDiff CutModel STModel ∞ U:=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp
      (N.productSmooth.comp (uS.prodMk contMDiff_id))
  let ZG:=fun t:ℝ=>(N.product (σ*h₀ (q t),q t)).val
  have Gsame:ZG=U∘q:=by
    funext t
    change (N.product (σ*(σ*u (q t)),q t)).val=(N.product (u (q t),q t)).val
    rw [←mul_assoc,ss,one_mul]
  have ok:0≤g (ZG t₀) (velocity ZG t₀) (velocity ZG t₀):=by
    rw [Gsame]
    let qv:TangentSpace CutModel (q t₀):=mfderiv RModel CutModel q t₀ (1:ℝ)
    have dv:velocity (U∘q) t₀=mfderiv CutModel STModel U (q t₀) qv:=by
      change mfderiv RModel STModel (U∘q) t₀ (1:ℝ)=_
      rw [mfderiv_comp t₀ (US.mdifferentiableAt (by simp)) qD] <;> rfl
    rw [dv]
    exact spacelike (Z t₀) (zV t₀) qv
  exact c30rTod5_the_actual_timelike_test_curve_cannot_have_unit_graph_height_slope_on_its_original_spacelike_section
    N g q h₀ σ t₀ (deriv (fun t=>h₀ (q t)) t₀) tContact dH qD neg ok

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_stationary_or_sharp_spacelike_section_of_one_extreme_rim_has_its_own_smooth_fixed_alpha_height_in_the_very_same_written_physical_metric
