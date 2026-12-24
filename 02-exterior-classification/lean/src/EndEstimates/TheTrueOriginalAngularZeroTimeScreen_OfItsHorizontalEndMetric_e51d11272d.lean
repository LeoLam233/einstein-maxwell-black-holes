import C30RTod6TheOriginalChargedGaussianHorizontalModelMatrixAndItsActualErnstWeightAreSmoothInOneTruePhysicalEndRoom
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators Matrix.Norms.Elementwise
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
open MeasureTheory Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "V₃" => (ℝ×(ℝ×ℝ))
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
open Metric TopologicalSpace
private def zeroSectionInclusionOK : SpaceModel→L[ℝ]E :=
   actualAxisRepack.symm.toContinuousLinearMap.comp ((0:SpaceModel→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ SpaceModel))

private theorem zeroSectionAxisOK (i:Ix3) : zeroSectionInclusionOK (endUnitAxis i)=eAxis i.succ:=by
  apply actualAxisRepack.injective
  change actualAxisRepack (actualAxisRepack.symm (0,endUnitAxis i))=actualAxisRepack (eAxis i.succ)
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · change (0:ℝ)=(eAxis i.succ) 0
    simp [eAxis,Fin.succ_ne_zero,Ne.symm]
  · ext j
    change endUnitAxis i j=(eAxis i.succ) j.succ
    simp [eAxis,endUnitAxis,eq_comm]

variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]

/-- The physical angular turn at time zero is the identity on every actual
spatial vector. Its time derivative is not replaced by that of the identity. -/
theorem c30rTod6_the_original_material_fixed_alpha_change_on_the_zero_plane_fixes_each_actual_spatial_tangent
    (i:C)(Φ:C×ℝ→C)(sm:ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)
    (init:∀y,Φ (y,0)=y)(grp:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))(x:SpaceModel)
    (inχ:chargedGaussianAngleProjection (actualAxisRepack.symm (0,x))∈(chartAt Y i).target):
    let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange (chartAt Y i) Φ (-1)
    let z:=actualAxisRepack.symm (0,x)
    Ψ z=z ∧ ∀j:Ix3,fderiv ℝ Ψ z (eAxis j.succ)=eAxis j.succ:=by
  intro Ψ z
  let a:=chartAt Y i
  let L:=zeroSectionInclusionOK
  let π:=c30rTod5CanonicalTravelSlots
  let K: Set SpaceModel:=(fun y=>chargedGaussianAngleProjection (L y)) ⁻¹' a.target
  have Ko:IsOpen K:=a.open_target.preimage (chargedGaussianAngleProjection.continuous.comp L.continuous)
  have xK:x∈K:=inχ
  have t(y:SpaceModel):(π (L y)).1=0:=by
    change (actualAxisRepack (actualAxisRepack.symm (0,y))).1=0
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have live(y:SpaceModel)(hy:y∈K):
       L y∈c30rTod5OriginalFixedAlphaCoordinateRoom a Φ (-1) ∧ Ψ (L y)=L y:=by
    have dir:(π (L y)).2.2∈a.target:=hy
    have point:Φ (a.symm (π (L y)).2.2,(-1)*((π (L y)).2.1*(π (L y)).1))=a.symm (π (L y)).2.2:=by rw [t,mul_zero,mul_zero,init]
    constructor
    · refine ⟨dir,?_⟩
      change Φ (a.symm (π (L y)).2.2,(-1)*((π (L y)).2.1*(π (L y)).1))∈a.source
      rw [point]
      exact a.map_target dir
    · apply π.injective
      change π (π.symm ((π (L y)).1,(π (L y)).2.1,a (Φ (a.symm (π (L y)).2.2,(-1)*((π (L y)).2.1*(π (L y)).1)))))=π (L y)
      rw [π.apply_symm_apply,point,a.right_inv dir]
  have as:ContMDiffOn PC PC ∞ a a.source:=contMDiffOn_chart (I:=PC) (n:=∞) (x:=i)
  have bs:ContMDiffOn PC PC ∞ a.symm a.target:=contMDiffOn_chart_symm (I:=PC) (n:=∞) (x:=i)
  have raw:=c30rTod5_the_actual_extreme_fixed_alpha_rechart_is_smooth_with_its_true_inverse_and_keeps_the_original_time_and_radius a Φ (-1) sm as bs init grp
  have diff:DifferentiableAt ℝ Ψ (L x):=(raw.2.2.1.contDiffAt (raw.1.mem_nhds (live x xK).1)).differentiableAt (by simp)
  have agree:(Ψ ∘ L)=ᶠ[𝓝 x](L:SpaceModel→E):=(Ko.eventually_mem xK).mono (fun y hy=>(live y hy).2)
  have chain:=(diff.hasFDerivAt.comp x L.hasFDerivAt).fderiv
  rw [agree.fderiv_eq,L.hasFDerivAt.fderiv] at chain
  refine ⟨(live x xK).2,fun j=>?_⟩
  have r:=congrArg (fun A:SpaceModel→L[ℝ]E=>A (endUnitAxis j)) chain.symm
  change fderiv ℝ Ψ (L x) (L (endUnitAxis j))=L (endUnitAxis j) at r
  have zx : zeroSectionInclusionOK x=z := rfl
  simp only [L,zeroSectionAxisOK] at r
  rw [←zx]
  exact r

/-- Intrinsic zero-time cylinder form of the original charged screen, in the
true ratio and angular coordinates; it uses D times the rank-one screen, not
the conformally rescaled sharp metric. -/
def c30rTod6OriginalChargedCylinderModelSlot
 (g:Y→L[ℝ]Y→L[ℝ]ℝ)(Γ r:ℝ)(V:Y)(e b ψ:ℝ)(i k:Ix3):ℝ:=
 let f:= -(g V V)
 let d:=((1-f+e^2+b^2)/2)^2+(ψ/2)^2
 let q:=1-f
 let γ₁:=g-((2-f)/q^2) • ((g V).smulRight (g V))
 let a:=originalLinearPhaseReading (eAxis i.succ)
 let t:=originalLinearPhaseReading (eAxis k.succ)
 d*(Γ*(a.2.1*t.2.1/r^2)+γ₁ a.2.2 t.2.2)

private theorem actualUnscaledZeroSlotsOK
 (g:Y→L[ℝ]Y→L[ℝ]ℝ)(Γ r:ℝ)(W V:Y)(e b ψ:ℝ)(i k:Ix3)(fneg: -(g V V)≤0):
 let f:= -(g V V)
 let d:=((1-f+e^2+b^2)/2)^2+(ψ/2)^2
 let q:=1-f
 (d/q)^(2/3:ℝ)*originalExtremeSharpHorizonSlot g Γ r W V 0 e b ψ i.succ k.succ =
 c30rTod6OriginalChargedCylinderModelSlot g Γ r V e b ψ i k:=by
 intro f d q
 have qp:0<q:=by dsimp only [q,f];linarith
 have u:0<(1-f+e^2+b^2)/2:=by dsimp only [f];nlinarith [sq_nonneg e,sq_nonneg b]
 have dp:0<d:=add_pos_of_pos_of_nonneg (sq_pos_of_pos u) (sq_nonneg _)
 have cancel:(d/q)^(2/3:ℝ)*(d/q)^(-(2/3):ℝ)=1:=by rw [←Real.rpow_add (div_pos dp qp)];norm_num
 have time(j:Ix3):(originalLinearPhaseReading (eAxis j.succ)).1=0:=by
   change (eAxis j.succ) 0=0
   simp [eAxis,Fin.succ_ne_zero,Ne.symm]
 have dd:(-ψ/2)^2=(ψ/2)^2:=by ring
 dsimp only [originalExtremeSharpHorizonSlot,c30rTod6OriginalChargedCylinderModelSlot,actualNHDegenerateStaticTimeModel]
 simp only [time,mul_zero,zero_mul,zero_smul,add_zero,zero_add,sub_zero,div_one,one_mul,zero_sub,neg_one_mul,dd,
   ContinuousLinearMap.smul_apply,smul_eq_mul]
 change (d/q)^(2/3:ℝ)*(((d/q)^(-(2/3):ℝ)*d*Γ)*_+((d/q)^(-(2/3):ℝ)*d)*_)=d*(Γ*_+_)
 linear_combination (norm := ring) d*(Γ*((originalLinearPhaseReading (eAxis i.succ)).2.1*(originalLinearPhaseReading (eAxis k.succ)).2.1/r^2)+
   (g-((2-f)/q^2) • ((g V).smulRight (g V))) (originalLinearPhaseReading (eAxis i.succ)).2.2 (originalLinearPhaseReading (eAxis k.succ)).2.2)*cancel

private theorem zeroAxesMatrixOK (J F:Matrix Ix4 Ix4 ℝ)(i k:Ix3)
    (columns:∀j:Ix3,∀a:Ix4,J a j.succ=eAxis j.succ a):
    (J.transpose*F*J) i.succ k.succ=F i.succ k.succ:=by
  classical
  simp only [Matrix.mul_apply,Matrix.transpose_apply,columns,eAxis]
  simp

def c30rTod6SameOriginalGammaAndRankOneScreenCylinder
    {H:ClassificationInput (M:=M) (S:=S)}{J:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H J i)
    (Γ:C→ℝ)(tr:C→ℝ×ℝ×ℝ)(P:ℝ→C→C)(up:Bool)(i:C)(x:SpaceModel)(a b:Ix3):ℝ:=
   let k:=chartAt Y i
   let z:=actualAxisRepack.symm (0,x)
   let β:=chargedGaussianAngleProjection z
   let y:=k.symm β
   let g:=originalChargedAngularGram (A i).A (chargedGaussianAngleInjection β)
   let V:=fderiv ℝ (fun w:ℝ×Y=>k (P (orientedStationaryTime up w.1) (k.symm w.2))) (0,β) (1,0)
   let t:=tr y
   c30rTod6OriginalChargedCylinderModelSlot g (Γ y) (axisRead 1 z) V t.1 t.2.1 t.2.2 a b

set_option maxRecDepth 8192 in
/-- The actual two zero-height model fields, evaluated on the same three
spatial columns where the graph estimates take place, give DΓ dr²/r²
and D times the rank-one angular metric with its original limiting potentials. -/
theorem c30rTod6_the_original_zero_time_charged_Gaussian_model_of_the_actual_horizontal_Gram_is_its_Gamma_radial_form_and_the_same_rank_one_angular_screen
 [PreconnectedSpace C] [T2Space C] [CompactSpace C] [Nonempty C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (radial:OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ)(W:(x:C)→TangentSpace PC x)(Φ:C×ℝ→C)
 (read:∀i y:C,y∈(chartAt Y i).source→chartAt Y i y∈Metric.ball (chartAt Y i i) (A i).d→
 mfderiv PC PC (chartAt Y i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chartAt Y i y))
 (sm:ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)(init:∀x,Φ (x,0)=x)
 (ic:∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)(grp:∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t))
 (inv:∀s y,Γ (Φ (y,s))=Γ y)
 (iso:∀s x,∀u v:TangentSpace PC x,actualOriginalChargedTangentGram A (Φ (x,s))
  (mfderiv PC PC (fun z=>Φ (z,s)) x u) (mfderiv PC PC (fun z=>Φ (z,s)) x v)=actualOriginalChargedTangentGram A x u v)
 (static:OriginalActualCorotatingChargedGaussianMetric A Γ Φ)

 (horizon:C→ℝ×ℝ×ℝ)(P:ℝ→C→C)(up:Bool)(i:C)(x:SpaceModel):
 let k:=chartAt Y i
 let z:=actualAxisRepack.symm (0,x)
 let β:=chargedGaussianAngleProjection z
 let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange k Φ (-1)
 let jac:E→Matrix Ix4 Ix4 ℝ:=fun y a b=>fderiv ℝ Ψ y (eAxis b) a
 let gLim:=fun y=>(jac y).transpose*(show Matrix Ix4 Ix4 ℝ from originalSharpExtremePhysicalLimit A Γ horizon P up i 0 (Ψ y))*(jac y)
 let ref:=fun (j:Fin 3)(y:E)=>originalSharpADMPotentialSlot j (horizon (k.symm (chargedGaussianAngleProjection y)))
 let G:=actualCorotatingLimitingMetric A Γ W Φ i
 let t:=originalSharpCorotatingWrittenVelocity P up i
 let aLim:=fun y=>((fun q:Fin 8→ℝ=>actualSharpEightD q/actualSharpEightQ q) (originalSharpSpacetimeBookEight 0 0 (actualSharpEndBookOfTrace 0 G (t 0) ref (Ψ y))))^(2/3:ℝ)
 β∈k.target→0<axisRead 1 z→β∈ball (k i) (A i).d→
 ∀a b:Ix3,aLim z*gLim z a.succ b.succ=c30rTod6SameOriginalGammaAndRankOneScreenCylinder A Γ horizon P up i x a b:=by
 letI : SecondCountableTopology C := ChartedSpace.secondCountable_of_sigmaCompact Y (M:=C)
 letI : MeasurableSpace C := borel C
 letI : BorelSpace C := ⟨rfl⟩
 intro k z β Ψ jac gLim ref G t aLim target pos own i₁ j₁
 obtain ⟨fixed,cs⟩:=c30rTod6_the_original_material_fixed_alpha_change_on_the_zero_plane_fixes_each_actual_spatial_tangent i Φ sm init grp x target
 have zread:Ψ z=z:=fixed
 have col(j:Ix3)(a:Ix4):jac z a j.succ=eAxis j.succ a:=congrArg (fun v:E=>v a) (cs j)
 have pull:gLim z i₁.succ j₁.succ=originalSharpExtremePhysicalLimit A Γ horizon P up i 0 z i₁.succ j₁.succ:=by
   change ((jac z).transpose*(show Matrix Ix4 Ix4 ℝ from originalSharpExtremePhysicalLimit A Γ horizon P up i 0 (Ψ z))*(jac z)) i₁.succ j₁.succ=_
   rw [zread,zeroAxesMatrixOK (jac z) _ _ _ col]
 let g:=originalChargedAngularGram (A i).A (chargedGaussianAngleInjection β)
 let Y₀:=fderiv ℝ (fun b:ℝ×Y=>k (P (orientedStationaryTime up b.1) (k.symm b.2))) (0,β) (1,0)
 let vt:=Y₀.1 • eAxis 2+Y₀.2 • eAxis 3
 let h:=horizon (k.symm β)
 let f:= -(g Y₀ Y₀)
 let q:=1-f
 let d:=((1-f+h.1^2+h.2.1^2)/2)^2+(h.2.2/2)^2
 let data:=originalSharpSpacetimeReadingBook 0 (G z) vt h.1 h.2.1 h.2.2
 let dd:=originalSharpSpacetimeBookEight 0 0 data
 have vel:t 0 z=vt:=by simp [t,originalSharpCorotatingWrittenVelocity,vt,Y₀,β,k]
 have piv:=the_same_true_degenerate_corotating_limiting_metric_has_the_actual_original_stationary_covector_and_its_rank_one_deformation_changes_only_the_same_angular_metric_and_the_common_scale
     A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso static i z pos own Y₀ 1 0
 have norm: -(chartB G z vt vt)=f:=piv.1
 have fn:f≤0:=norm ▸ piv.2.1
 have rd:dd 1=f:=(the_true_field_book_stationary_square_of_any_limiting_matrix_is_its_actual_bilinear_value_on_the_same_written_velocity 0 G z vt h.1 h.2.1 h.2.2).trans norm
 have lambdaOne:actualSharpEightLambda dd=1:=by change ((1-(0:ℝ))/(1+0))=1;norm_num
 have qe:actualSharpEightQ dd=q:=by change 1-actualSharpEightLambda dd*dd 1=q;rw [lambdaOne,rd,one_mul]
 have de:actualSharpEightD dd=d:=by
   change ((1-dd 1+h.1^2+h.2.1^2)/2+0*(1-(1-dd 1+h.1^2+h.2.1^2)/2))^2+((0-1)*h.2.2/2)^2=d
   rw [rd];dsimp only [d];ring
 have scale:aLim z=(d/q)^(2/3:ℝ):=by
   dsimp only [aLim];rw [zread]
   change (actualSharpEightD (originalSharpSpacetimeBookEight 0 0 (originalSharpSpacetimeReadingBook 0 (G z) (t 0 z) h.1 h.2.1 h.2.2)) /
     actualSharpEightQ (originalSharpSpacetimeBookEight 0 0 (originalSharpSpacetimeReadingBook 0 (G z) (t 0 z) h.1 h.2.1 h.2.2)))^(2/3:ℝ)=_
   rw [vel]
   change (actualSharpEightD dd/actualSharpEightQ dd)^(2/3:ℝ)=_
   rw [de,qe]
 rw [scale,pull]
 exact actualUnscaledZeroSlotsOK g (Γ (k.symm β)) (axisRead 1 z) (chargedNativePhysicalDriftVector (A i).A (Γ∘k.symm) β) Y₀ h.1 h.2.1 h.2.2 i₁ j₁ fn
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_material_fixed_alpha_change_on_the_zero_plane_fixes_each_actual_spatial_tangent
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_zero_time_charged_Gaussian_model_of_the_actual_horizontal_Gram_is_its_Gamma_radial_form_and_the_same_rank_one_angular_screen
