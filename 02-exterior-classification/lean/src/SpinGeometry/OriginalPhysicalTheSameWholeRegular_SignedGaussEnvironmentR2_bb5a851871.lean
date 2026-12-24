import C30RTod6EachActualOrdinaryAndMixedPositiveReceiverProducesItsOwnOriginalErnstAndBoostDataAndTheOpenRealParameterDomainOfItsGenuineNormalizedMetric
import C30RSeatSpin.OriginalPhysicalTheSameMeasuredSignedChamberReadsItsTwoActualGaussTensorsAndPhysicalUnitNormal
import C30RTod5TheLiteralFiniteNormalAndAngularZoomReadsTheSameOriginalTimeInItsRegularSignedPhysicalRoomR3
import C30RTod6TheThreeActualNormalizedRoofSlopesOfTheRecedingMaximalFillingsSupplyTheWholeRegularRimExtractionInTheOriginalCorotatingMeridianAtTheSameMovingEvents
import C30RTod6TheSameReflectedFiniteLimitAndItsActualMovingRoofSamplesPopulateThePhysicalRimExtractionItselfWithoutRegisteringAnotherObserverNormalOrPressureLimit
import C30RSeatSpin.OriginalPhysicalTheSameExactRegularPositiveRoomIsSmoothBothWaysFromItsGenuineSpacetimeEventRankR2

/-! The common regular radius and original material angle identify the
selected positive reflected chart point with the true uncut section.
The positive four-coordinate read agrees with the corresponding measured
central zoom, so smoothness of the same original writer is retained. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix TopologicalSpace
open Tod3.RestHarmonic Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open EMClassification.C30RSeatEnds
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
variable {M S Y:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace Y]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)

local notation "R" => (ℝ×Ω)

private theorem tod2CompatAffineMeridianRecovery
    (ε : ℝ) (pos : 0<ε) (y : Ω) (p : R) :
    let v := c30rTod6TrueNormalizedPositiveMeridianLinear ε (p-(0,y))
    (ε*v 0,(y.1+ε*v 1,y.2+ε*v 2))=p := by
  intro v
  obtain ⟨r,x,z⟩ := p
  apply Prod.ext
  · change ε*v 0=r
    simp [v,c30rTod6TrueNormalizedPositiveMeridianLinear,ContinuousLinearMap.smulRight_apply,endUnitAxis,pos.ne',
      mul_assoc,mul_comm,mul_left_comm] <;> field_simp <;> ring
  · apply Prod.ext
    · change y.1+ε*v 1=x
      simp [v,c30rTod6TrueNormalizedPositiveMeridianLinear,ContinuousLinearMap.smulRight_apply,endUnitAxis,pos.ne',
        mul_assoc,mul_comm,mul_left_comm] <;> field_simp <;> ring
    · change y.2+ε*v 2=z
      simp [v,c30rTod6TrueNormalizedPositiveMeridianLinear,ContinuousLinearMap.smulRight_apply,endUnitAxis,pos.ne',
        mul_assoc,mul_comm,mul_left_comm] <;> field_simp <;> ring

private theorem tod2CompatRawMeridianEqualsTrueZoom
    (ε μ ν κ : ℝ) (ep : 0<ε) (kp : 0<κ) (y : Ω) (h : V→ℝ) :
    let C := fun a : R=>c30rTod6TrueNormalizedPositiveMeridianLinear ε (a-(0,y))
    let β := fun a : R=>κ*h (C a)
    let g := fun a : R=>actualAxisRepack.symm (c30rTod6MovingTrueRindlerTime β a,
      c30rTod6ActualRegularAngularPoint (c30rTod6MovingTrueRindlerSpace β a))
    ∀ a : R,
      c30rTod6PhysicalNullRelabel μ ν (g a)=
        c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ (actualAxisRepack.symm (h (C a),C a)) := by
  intro C β g a
  let v := C a
  let j := actualAxisRepack.symm (h v,v)
  let P := c30rTod6MovingTrueRindlerSpace β a
  have A := tod2CompatAffineMeridianRecovery ε ep y a
  have ra : ε*v 0=a.1 := congrArg Prod.fst A
  have ang : (y.1+ε*v 1,y.2+ε*v 2)=a.2 := congrArg Prod.snd A
  have a₁ : y.1+ε*v 1=a.2.1 := congrArg Prod.fst ang
  have a₂ : y.2+ε*v 2=a.2.2 := congrArg Prod.snd ang
  have z1 : (g a) 1=a.1*Real.cosh (β a) := by
    change (c30rTod6ActualRegularAngularPoint P) 0=_
    simp [P,c30rTod6MovingTrueRindlerSpace,c30rTod6ActualRegularAngularPoint,endUnitAxis]
  have z2 : (g a) 2=a.2.1 := by
    change (c30rTod6ActualRegularAngularPoint P) 1=_
    simp [P,c30rTod6MovingTrueRindlerSpace,c30rTod6ActualRegularAngularPoint,endUnitAxis]
  have z3 : (g a) 3=a.2.2 := by
    change (c30rTod6ActualRegularAngularPoint P) 2=_
    simp [P,c30rTod6MovingTrueRindlerSpace,c30rTod6ActualRegularAngularPoint,endUnitAxis]
  have regular : g a=c30rTod5ActualRegularPositiveFiniteZoom κ ε y j := by
    apply c30rTod5CanonicalTravelSlots.injective
    rw [c30rTod5ActualRegularPositiveFiniteZoom,ContinuousLinearEquiv.apply_symm_apply]
    change ((g a) 0,(g a) 1,(g a) 2,(g a) 3)=
      (ε*v 0*Real.sinh (β a),ε*v 0*Real.cosh (β a),y.1+ε*v 1,y.2+ε*v 2)
    rw [ra,a₁,a₂,z1,z2,z3]
    rfl
  rw [regular]
  exact (c30rTod5_the_true_signed_finite_zoom_reads_both_original_null_units_and_its_actual_regular_clock_on_the_whole_positive_ratio_room μ ν κ ε kp ep y).2.1 j


theorem c30rTod2_the_true_central_zoom_and_literal_original_product_of_the_same_regular_positive_graph_in_the_canonical_signed_Gauss_environment
    (N:RestActualOriginalPhysicalEndReceipt H τ)(w:Q→ℝ)
    (e:OpenPartialHomeomorph Q (ℝ×Y))(k:OpenPartialHomeomorph Y Ω)(P:StationaryFlow Y)
    (reg:OpenPartialHomeomorph Q (ℝ×Y))(X:E→M)(μ ν κ:ℝ)(kp:0<κ)
    (raw:Opens E)(v:ℝ×Ω→ℝ)(h:ℝ×Y→ℝ)(inv:ℝ×Y→ℝ)(σ:V→ℝ)(s:ℝ)(y:Y)(hy:y∈k.source):
    let a:ℝ×Y:=(s,y)
    let r:=inv a
    let p:ℝ×Ω:=(r,k y)
    let clock:=fun p:ℝ×Ω=>κ*v p
    let z:=c30rTod6ActualRegularAngularPoint (s,k y)
    let J:=actualStationaryGraphWrittenInclusion σ
    let C:=c30rTod6PhysicalNullRelabel μ ν
    let q:=e.symm (-Real.log r,P.eval (-v p) (k.symm p.2))
    let g:=actualAxisRepack.symm (c30rTod6MovingTrueRindlerTime clock p,
      c30rTod6ActualRegularAngularPoint (c30rTod6MovingTrueRindlerSpace clock p))
    0<r → v p=h (r,y) → r*Real.cosh (κ*h (r,y))=s →
    reg.symm a=e.symm (-Real.log r,P.eval (-h (r,y)) y) →
    σ (c30rTod6ActualRegularAngularPoint (c30rTod6MovingTrueRindlerSpace clock p))=
      r*Real.sinh (clock p) →
    C g∈c30rTod6GenuineTwoOpenPositiveAxes raw →
    X (C g)=(N.product (w q,q)).val →
    C (J z)∈c30rTod6GenuineTwoOpenPositiveAxes raw ∧
    X (C (J z))=(N.product (w (reg.symm a),reg.symm a)).val ∧
    C (J z)=c30rTod5LiftArmScreen (k y)+r •
      actualTwoRatioRindlerShape μ ν κ (actualAxisRepack.symm (v p,endUnitAxis 0)):=by
  intro a r p clock z J C q g rp same shape back roof pos event
  have norm:c30rTod6MovingTrueRindlerSpace clock p=(s,k y):=by
    change (r*Real.cosh (κ*v p),k y)=(s,k y)
    rw [same,shape]
  have hr:σ z=r*Real.sinh (clock p):=by
    change σ (c30rTod6ActualRegularAngularPoint (s,k y))=_
    rwa [norm] at roof
  have G:J z=g:=by
    change actualAxisRepack.symm (σ z,z)=
      actualAxisRepack.symm (c30rTod6MovingTrueRindlerTime clock p,
        c30rTod6ActualRegularAngularPoint (c30rTod6MovingTrueRindlerSpace clock p))
    rw [norm,hr]
    rfl
  have qReg:q=reg.symm a:=by
    change e.symm (-Real.log r,P.eval (-v p) (k.symm (k y)))=reg.symm a
    rw [same,k.left_inv hy,back]
  have normalize:c30rTod6TrueNormalizedPositiveMeridianLinear r (p-(0,k y))=endUnitAxis 0:=by
    let v₀:=c30rTod6TrueNormalizedPositiveMeridianLinear r (p-(0,k y))
    have recov:=tod2CompatAffineMeridianRecovery r rp (k y) p
    have r0:r*v₀ 0=r:=congrArg Prod.fst recov
    have ra:((k y).1+r*v₀ 1,(k y).2+r*v₀ 2)=k y:=congrArg Prod.snd recov
    have r1:r*v₀ 1=0:=by linarith only [congrArg Prod.fst ra]
    have r2:r*v₀ 2=0:=by linarith only [congrArg Prod.snd ra]
    have v0:v₀ 0=1:=mul_left_cancel₀ rp.ne' (by rwa [mul_one])
    have v1:v₀ 1=0:=(mul_eq_zero.mp r1).resolve_left rp.ne'
    have v2:v₀ 2=0:=(mul_eq_zero.mp r2).resolve_left rp.ne'
    have each (j:Ix3):v₀ j=(endUnitAxis 0) j:=by
      fin_cases j
      · exact v0.trans (by simp [endUnitAxis])
      · exact v1.trans (by simp [endUnitAxis])
      · exact v2.trans (by simp [endUnitAxis])
    apply PiLp.ext
    intro j
    exact each j
  have rawEq:=tod2CompatRawMeridianEqualsTrueZoom
    r μ ν κ rp kp (k y) (fun _:V=>v p) p
  have fit:C g=c30rTod5LiftArmScreen (k y)+r • actualTwoRatioRindlerShape μ ν κ (actualAxisRepack.symm (v p,endUnitAxis 0)):=by
    change C g=c30rTod5LiftArmScreen (k y)+r • actualTwoRatioRindlerShape μ ν κ
      (actualAxisRepack.symm (v p,c30rTod6TrueNormalizedPositiveMeridianLinear r (p-(0,k y)))) at rawEq
    rwa [normalize] at rawEq
  rw [G]
  exact ⟨pos,by rwa [qReg] at event,fit⟩

/-- Nondegeneracy of the actual signed zero metric promotes its same
positive four-slot physical reader to the genuine rank hypothesis used
by the exact original positive graph chart. -/
theorem c30rTod2_the_true_positive_canonical_metric_slots_give_the_full_rank_of_its_original_writer_in_the_signed_Gauss_environment
    (Qe:ActualNormalizedErnstPotentials H)(F:E→M)(A:Cov2)(z:E)
    (sm:ContMDiffAt STModel STModel ∞ F z)(det:IsUnit (A z).det)
    (slots:∀u v,chartB A z u v=c30rGlobalSharpTensor Qe 0 (F z)
      (mfderiv STModel STModel F z u) (mfderiv STModel STModel F z v)):
    PhysicalRegularAt F z:=by
  refine ⟨sm,?_⟩
  intro u v eq
  apply horizon_chartB_injective_of_det A z det
  ext b
  rw [slots,slots,eq]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_true_central_zoom_and_literal_original_product_of_the_same_regular_positive_graph_in_the_canonical_signed_Gauss_environment
#print axioms EMClassification.Tod4.c30rTod2_the_true_positive_canonical_metric_slots_give_the_full_rank_of_its_original_writer_in_the_signed_Gauss_environment
