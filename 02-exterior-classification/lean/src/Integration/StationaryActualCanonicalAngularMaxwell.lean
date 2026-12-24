import integration_tod3.StationaryActualErnstPrimitiveBox
import integration_tod3.StationaryActualRankJointGeometry
import integration_tod3.StationaryActualAngularMaxwellSource
import integration_tod3.StationaryActualRegisteredMaxwellBoth

/-! The true canonical polynomial primitive supplies the angular
B=dζ Maxwell source on its actual regular chart. Its smooth
angle jets and normalization are produced here, not inputs. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter Set StationaryRicci
open scoped Topology ContDiff
noncomputable section

theorem actual_primitiveTheta_as_angle (U : SpaceTimeModel→ℂ) (H : SpaceTimeModel→Two)
    (t : ℝ) (x : SpaceTimeModel) :
    registeredPrimitiveTheta U H (Real.cos t) x=
      thetaForm (fun y=>chiAngle (U y) t) (fun y=>star (chiAngle (U y) t))
        (fun y i j=>cAngle (H y i j) t) (fun y i j=>star (cAngle (H y i j) t)) x := by
  have e (i j : Ix) : ((cosAngle t-1)/2)*H x i j=cAngle (H x i j) t := by unfold cAngle; ring
  funext i j
  unfold registeredPrimitiveTheta thetaForm scaleForm
  change star (chiAngle (U x) t)*(((cosAngle t-1)/2)*H x i j)+
    chiAngle (U x) t*star (((cosAngle t-1)/2)*H x i j)=_
  rw [e i j]

theorem actual_canonical_angle_B_read
    (U : SpaceTimeModel→ℂ) (H : SpaceTimeModel→Two) (w₀ wh : SpaceTimeModel→V4)
    (Ω : Set SpaceTimeModel) (hΩ : IsOpen Ω) (t : ℝ) (x : SpaceTimeModel) (hx : x∈Ω)
    (hχ : chiAngle (U x) t≠0)
    (hU : ∀ y∈Ω,ContDiffAt ℝ ∞ U y)
    (R₀ : ∀ i,ContDiffOn ℝ ∞ (fun y=>w₀ y i) Ω)
    (Rh : ∀ i,ContDiffOn ℝ ∞ (fun y=>wh y i) Ω)
    (wStat : ∀ s i,translationInvariantOn (eAxis 0) (fun y=>registeredPrimitive w₀ wh y s i) Ω)
    (wNorm : ∀ y∈Ω,∀ s,registeredPrimitive w₀ wh y s 0=1-(registeredAngleDenPoly U).eval y s)
    (wCurl : ∀ y∈Ω,∀ s,dOne (dChartOne (fun z=>realToComplexSlot (registeredPrimitive w₀ wh z s)) y)=
      registeredPrimitiveTheta U H s y)
    (i j : Ix) :
    let w := registeredParamAnglePrimitive (registeredPrimitive w₀ wh)
    let ζ := actualAngleZetaField (registeredAngleD U) w t
    writtenZetaExterior ζ x i j=2*(registeredAngleSecond U H w t x i j).re := by
  let w := registeredParamAnglePrimitive (registeredPrimitive w₀ wh)
  let D := registeredAngleD U
  have qW (n : ℕ∞ω) (hn : n≤∞) (u : ℝ) (y : SpaceTimeModel) (hy : y∈Ω) (a : Ix) :
      ContDiffAt ℝ n (fun p : ℝ×SpaceTimeModel=>w p.1 p.2 a) (u,y) :=
    actual_registered_primitive_joint_reg w₀ wh (u,y) n a
      (((R₀ a y hy).contDiffAt (hΩ.mem_nhds hy)).of_le hn)
      (((Rh a y hy).contDiffAt (hΩ.mem_nhds hy)).of_le hn)
  have wreg (u : ℝ) (y : SpaceTimeModel) (hy : y∈Ω) (a : Ix) :
      DifferentiableAt ℝ (fun z=>w u z a) y :=
    ((qW 2 (by simp) u y hy a).comp y (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by decide)
  have wDot (a : Ix) : DifferentiableAt ℝ (fun z=>angleOneFormDot w t z a) x :=
    (actual_timeSlice_smooth _ t x (qW 3 (by simp) t x hx a)).differentiableAt (by decide)
  have DDot : DifferentiableAt ℝ (angleScalarDot D t) x :=
    (actual_timeSlice_smooth _ t x (actual_registered_joint_den U Ω 3
      (fun z hz=>(hU z hz).of_le (by simp)) t x hx)).differentiableAt (by decide)
  have norm (u : ℝ) (y : SpaceTimeModel) (hy : y∈Ω) : w u y 0=1-D u y := by
    have N := wNorm y hy (Real.cos u)
    rw [actual_registered_den_poly_eval] at N
    exact N
  exact actual_registered_primitive_sources_same_second U H w Ω Set.univ hΩ isOpen_univ t (mem_univ _) x hx hχ
    ((hU x hx).differentiableAt (by simp)) (qW 2 (by simp) t x hx)
    (fun u _=>wreg u x hx) wDot DDot (fun u _ a=>wStat (Real.cos u) a)
    (fun u _ y hy=>norm u y hy)
    (fun u _ y hy=>(wCurl y hy (Real.cos u)).trans (actual_primitiveTheta_as_angle U H u y))
    (fun u _=>wreg u) i j

theorem actual_canonical_B_coclosed
    (g : Cov2) (U : SpaceTimeModel→ℂ) (H : SpaceTimeModel→Two) (w₀ wh : SpaceTimeModel→V4)
    (Ω : Set SpaceTimeModel) (hΩ : IsOpen Ω) (t : ℝ) (x : SpaceTimeModel) (hx : x∈Ω)
    (hχ : chiAngle (U x) t≠0)
    (hU : ∀ y∈Ω,ContDiffAt ℝ ∞ U y)
    (R₀ : ∀ i,ContDiffOn ℝ ∞ (fun y=>w₀ y i) Ω)
    (Rh : ∀ i,ContDiffOn ℝ ∞ (fun y=>wh y i) Ω)
    (wStat : ∀ s i,translationInvariantOn (eAxis 0) (fun y=>registeredPrimitive w₀ wh y s i) Ω)
    (wNorm : ∀ y∈Ω,∀ s,registeredPrimitive w₀ wh y s 0=1-(registeredAngleDenPoly U).eval y s)
    (wCurl : ∀ y∈Ω,∀ s,dOne (dChartOne (fun z=>realToComplexSlot (registeredPrimitive w₀ wh z s)) y)=
      registeredPrimitiveTheta U H s y)
    (hP₂ : let w := registeredParamAnglePrimitive (registeredPrimitive w₀ wh)
      let g' := registeredAngleMetric g U w t
      let P₂ := registeredAngleSecond U H w t
      (∀ i j,DifferentiableAt ℝ (fun y=>P₂ y i j) x) ∧
      dTwo (dChartTwo P₂ x)=0 ∧
      (∀ y∈Ω,chiAngle (U y) t≠0 → IsWrittenSelfDual g' P₂ y)) :
    let w := registeredParamAnglePrimitive (registeredPrimitive w₀ wh)
    let g' := registeredAngleMetric g U w t
    let ζ := actualAngleZetaField (registeredAngleD U) w t
    ∀ i j k,exteriorDerivative (hodgeTwo g' (writtenZetaExterior ζ)) x i j k=0 := by
  let w := registeredParamAnglePrimitive (registeredPrimitive w₀ wh)
  let g' := registeredAngleMetric g U w t
  let P₂ := registeredAngleSecond U H w t
  let ζ := actualAngleZetaField (registeredAngleD U) w t
  have ey : ∀ᶠ y in 𝓝 x,y∈Ω := hΩ.mem_nhds hx
  have e : ∀ᶠ y in 𝓝 x,y∈Ω ∧ chiAngle (U y) t≠0 := ey.and
    ((actual_chi_angle_contDiffAt U t x ∞ (hU x hx)).continuousAt.eventually
      (isOpen_compl_singleton.mem_nhds hχ))
  exact actual_coclosed_angular_source_from_second_field g' (writtenZetaExterior ζ) P₂ x
    (e.mono (fun y hy i j=>actual_canonical_angle_B_read U H w₀ wh Ω hΩ t y hy.1 hy.2
      hU R₀ Rh wStat wNorm wCurl i j))
    (e.mono (fun y hy=>(hP₂.2.2 y hy.1 hy.2).1)) hP₂.1 hP₂.2.1

#print axioms actual_canonical_angle_B_read
#print axioms actual_canonical_B_coclosed
end
end EMClassification.Tod3.StationaryTransform

