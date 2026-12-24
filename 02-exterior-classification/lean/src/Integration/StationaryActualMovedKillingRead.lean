import integration_tod3.StationaryActualShiftedKillingField
import integration_tod3.StationaryActualRegisteredMaxwellBoth
import integration_tod3.StationaryActualRotationPointGeometry

/-! The K_c−2fG in both the angular stress and the horizontal
proof is exactly dy+i*'dy. This consumes the original corrected
H+2 bar Φ F and the same normalized real primitive w. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter Set StationaryRicci
open scoped Topology BigOperators
noncomputable section

theorem actual_flat_stationTime_is_coordinate (g : R4) (i : Ix) :
    stationaryFlat g stationTime i=g 0 i := by
  simp [stationaryFlat,Matrix.vecMul_apply,dotProduct,Matrix.col,stationTime,ite_mul]

theorem actual_norm_stationTime_is_coordinate (g : R4) :
    stationaryNorm g stationTime= -g 0 0 := by
  unfold stationaryNorm
  rw [show stationaryFlat g stationTime ⬝ᵥ stationTime=stationaryFlat g stationTime 0 by
    simp [dotProduct,stationTime,mul_ite],actual_flat_stationTime_is_coordinate]

theorem actual_registered_KillingCombo_selfDual
    (g : Cov2) (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (t : ℝ) (x : SpaceTimeModel)
    (fD : IsWrittenSelfDual g F x) (hD : IsWrittenSelfDual g H x) :
    IsWrittenSelfDual g (registeredAngleKillingCombo g U Φ F H t) x := by
  let k₁ := fun y=>scaleForm (2*star (Φ y)) (F y)
  let k₂ := fun y=>scaleForm
    (-2*(stationaryNorm (g y) stationTime:ℂ)*((cosAngle t-1)/(2*chiAngle (U y) t))) (H y)
  have e : registeredAngleKillingCombo g U Φ F H t=
      (fun y=>addForms (addForms (H y) (k₁ y)) (k₂ y)) := by
    funext y i j
    unfold registeredAngleKillingCombo writtenAngleKillingCombo k₁ k₂ scaleForm addForms gAngle rotatedG chiAngle
    ring
  rw [e]
  exact actual_writtenSelfDual_add g _ _ x
    (actual_writtenSelfDual_add g _ _ x hD (actual_writtenSelfDual_complex_scale g F _ x fD))
    (actual_writtenSelfDual_complex_scale g H _ x hD)

theorem actual_registered_movedKilling_read
    (g : Cov2) (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (w : ℝ→SpaceTimeModel→V4) (t : ℝ) (x : SpaceTimeModel)
    (hχ : chiAngle (U x) t≠0)
    (normW : ∀ᶠ y in 𝓝 x,w t y 0=1-registeredAngleD U t y)
    (dg : ∀ i j,DifferentiableAt ℝ (fun y=>g y i j) x)
    (dU : DifferentiableAt ℝ U x)
    (dW : ∀ i,DifferentiableAt ℝ (fun y=>w t y i) x)
    (statG : ∀ i j,chartPartial (fun y=>g y i j) x 0=0)
    (statW : ∀ i,chartOnePartial (w t) x 0 i=0)
    (wCurl : dOne (dChartOne (fun y=>realToComplexSlot (w t y)) x)=
      thetaForm (fun y=>chiAngle (U y) t) (fun y=>star (chiAngle (U y) t))
        (fun y a b=>cAngle (H y a b) t) (fun y a b=>star (cAngle (H y a b) t)) x)
    (correctedH : ∀ i j,(H x i j+2*star (Φ x)*F x i j).re=
      writtenZetaExterior (writtenStationaryY g) x i j)
    (i j : Ix) :
    (registeredMovedKilling g U Φ F H w t x i j).re=
      writtenZetaExterior (writtenStationaryY (registeredAngleMetric g U w t)) x i j := by
  let D := registeredAngleD U t
  let Y := fun y=>stationaryFlat (g y) stationTime
  let f := fun y=>stationaryNorm (g y) stationTime
  have d0 : 0<D x := Complex.normSq_pos.mpr hχ
  have hχr : DifferentiableAt ℝ (fun y=>chiAngle (U y) t) x :=
    dU.add ((differentiableAt_const _).mul ((differentiableAt_const _).sub dU))
  have dD : DifferentiableAt ℝ D x := by
    have r : DifferentiableAt ℝ (fun y=>(chiAngle (U y) t).re) x := Complex.reCLM.differentiableAt.comp x hχr
    have z : DifferentiableAt ℝ (fun y=>(chiAngle (U y) t).im) x := Complex.imCLM.differentiableAt.comp x hχr
    unfold D registeredAngleD
    simp only [Complex.normSq_apply]
    exact (r.mul r).add (z.mul z)
  have width : ∀ᶠ y in 𝓝 x,0<D y ∧ (∑ a,stationTime a*w t y a)=1-D y :=
    (dD.continuousAt.eventually (isOpen_Ioi.mem_nhds d0)).and
      (normW.mono (fun y hy=>by simpa [stationTime,ite_mul] using hy))
  have yRead (a : Ix) : (fun z=>Y z a)=(fun z=>g z 0 a) :=
    funext (fun z=>actual_flat_stationTime_is_coordinate (g z) a)
  have fRead : f=(fun y=> -g y 0 0) := funext (fun z=>actual_norm_stationTime_is_coordinate (g z))
  have df : DifferentiableAt ℝ f x := by rw [fRead]; exact (dg 0 0).neg
  have dY (a : Ix) : DifferentiableAt ℝ (fun y=>Y y a) x := by rw [yRead]; exact dg 0 a
  have sY (a : Ix) : chartOnePartial Y x 0 a=0 := by unfold chartOnePartial; rw [yRead]; exact statG 0 a
  have tY : (fun y=>Y y 0)=ᶠ[𝓝 x] (fun y=>0-f y) := by
    rw [yRead,fRead]
    simp
  have iW := actual_timeContract_of_real_stationary_exterior (w t) D x 1 dD dW statW normW
  have iY := actual_timeContract_of_real_stationary_exterior Y f x 0 df dY sY tY
  have localRead (a b : Ix) :
      (registeredAngleKillingCombo g U Φ F H t x a b).re=
        realExteriorChart Y x a b-f x/D x*realExteriorChart (w t) x a b := by
    have eW := actual_primitive_angle_dw_formula U H w t x dW hχ wCurl a b
    have writeY : realExteriorChart Y x a b=writtenZetaExterior (writtenStationaryY g) x a b := by
      have E : Y=writtenStationaryY g := by
        funext y i
        exact congrFun (yRead i) y
      rw [E]
      rfl
    unfold registeredAngleKillingCombo writtenAngleKillingCombo
    rw [Complex.sub_re,Complex.mul_re]
    have eq : ((2:ℂ)*(f x:ℂ)).re=2*f x ∧ ((2:ℂ)*(f x:ℂ)).im=0 := by
      constructor <;> norm_num
    change (H x a b+2*star (Φ x)*F x a b).re-
      (((2:ℂ)*(f x:ℂ)).re*(gAngle (U x) (H x a b) t).re-
        ((2:ℂ)*(f x:ℂ)).im*(gAngle (U x) (H x a b) t).im)=_
    rw [eq.1,eq.2,zero_mul,sub_zero,correctedH a b,←writeY,eW]
    change _=realExteriorChart Y x a b-f x/D x*(2*D x*(gAngle (U x) (H x a b) t).re)
    field_simp [d0.ne']
  have ratio : DifferentiableAt ℝ (fun y=>f y/D y) x := by
    simp only [div_eq_mul_inv]
    exact df.mul ((differentiableAt_inv d0.ne').comp x dD)
  have R := actual_movedKilling_exterior_read g (fun _=>stationTime) (w t) D x
    (registeredAngleKillingCombo g U Φ F H t) i j d0 width
    ratio dW dY dD iW iY localRead
  have eq : (fun u=>stationaryFlat (registeredAngleMetric g U w t u) stationTime)=
      writtenStationaryY (registeredAngleMetric g U w t) := by
    funext y a
    rw [actual_flat_stationTime_is_coordinate]
    rfl
  change (registeredMovedKilling g U Φ F H w t x i j).re=
    realExteriorChart (fun u=>stationaryFlat (registeredAngleMetric g U w t u) stationTime) x i j at R
  rw [eq] at R
  exact R

theorem actual_registered_movedKilling_selfDual
    (g : Cov2) (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (w : ℝ→SpaceTimeModel→V4) (t : ℝ) (x : SpaceTimeModel)
    (hχ : chiAngle (U x) t≠0)
    (hW : w t x 0=1-registeredAngleD U t x)
    (hLor : (g x).det<0)
    (Fdual : IsWrittenSelfDual g F x) (Hdual : IsWrittenSelfDual g H x) :
    IsWrittenSelfDual (registeredAngleMetric g U w t) (registeredMovedKilling g U Φ F H w t) x := by
  have old := actual_registered_KillingCombo_selfDual g U Φ F H t x Fdual Hdual
  apply actual_rank_Hodge_dual_pair _ _ _ _ _ x (Complex.normSq_pos.mpr hχ) _ hLor old.1 old.2
  simpa [stationTime,ite_mul] using hW

#print axioms actual_registered_KillingCombo_selfDual
#print axioms actual_registered_movedKilling_read
#print axioms actual_registered_movedKilling_selfDual
end
end EMClassification.Tod3.StationaryTransform

