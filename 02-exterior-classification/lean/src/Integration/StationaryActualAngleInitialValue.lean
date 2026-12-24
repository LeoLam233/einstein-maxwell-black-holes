import integration_tod3.StationaryActualRicciPhysicalSource
import integration_tod3.StationaryActualAngleOperands
import integration_tod3.StationaryRankPhysicalMaxwell

/-! The concrete manuscript angle family based at the original
stationary physical field. Choosing the canonical local w with
w(1)=0 gives exactly the original Ricci residual at θ=0. -/
namespace EMClassification.Tod3.StationaryTransform
open Tod4 StationaryRicci
open scoped BigOperators Topology
noncomputable section

def registeredAngleD (U : SpaceTimeModel→ℂ) (t : ℝ) (x : SpaceTimeModel) : ℝ :=
  Complex.normSq (chiAngle (U x) t)

def registeredAngleMetric (g₀ : Cov2) (U : SpaceTimeModel→ℂ)
    (w : ℝ→SpaceTimeModel→V4) (t : ℝ) : Cov2 :=
  transformedPhysicalMetric (fun _=>stationTime) (w t) (registeredAngleD U t) g₀

def registeredAngleFirst (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (w : ℝ→SpaceTimeModel→V4) (t : ℝ) (x : SpaceTimeModel) : Two :=
  rankScaledField (fun y=>star (chiAngle (U y) t)) (fun _=>stationTime)
      (w t) (registeredAngleD U t)
      (fun y=>writtenAngleZFirst (U y) (Φ y) (F y) (H y) t) x

def registeredAngleSecond (U : SpaceTimeModel→ℂ) (H : SpaceTimeModel→Two)
    (w : ℝ→SpaceTimeModel→V4) (t : ℝ) (x : SpaceTimeModel) : Two :=
  rankScaledField (fun y=>star (chiAngle (U y) t)) (fun _=>stationTime)
      (w t) (registeredAngleD U t) (fun y=>writtenAngleZSecond (U y) (H y) t) x

theorem actual_angle_zero_coefficients (U Φ : ℂ) (F H : Two) :
    chiAngle U 0=1 ∧ writtenAngleZFirst U Φ F H 0=F ∧ writtenAngleZSecond U H 0=0 := by
  have e : chiAngle U 0=1 := by
    unfold chiAngle cosAngle denominator
    simp
  refine ⟨e,?_,?_⟩
  · funext i j
    unfold writtenAngleZFirst gAngle rotatedG cosAngle
    simp
  · funext i j
    change secondZ U (cosAngle 0) (sinAngle 0) (H i j)=0
    rw [exact_auxiliary_secondZ U (cosAngle 0) (sinAngle 0) (H i j)
      (show chiAngle U 0≠0 by rw [e]; exact one_ne_zero)]
    simp [sinAngle]

theorem actual_angle_zero_rankMetric
    (g₀ : Cov2) (U : SpaceTimeModel→ℂ) (w : ℝ→SpaceTimeModel→V4)
    (x : SpaceTimeModel) (w0 : w 0 x=0) :
    registeredAngleD U 0 x=1 ∧ actualRankA stationTime (w 0 x) (registeredAngleD U 0 x)=1 ∧
      registeredAngleMetric g₀ U w 0 x=g₀ x := by
  have χ0 := (actual_angle_zero_coefficients (U x) 0 0 0).1
  have D0 : registeredAngleD U 0 x=1 := by unfold registeredAngleD; rw [χ0]; simp
  have A0 : actualRankA stationTime (w 0 x) (registeredAngleD U 0 x)=1 := by
    unfold actualRankA
    ext i j
    simp [w0,D0,Matrix.add_apply,rankTerm_slot]
  refine ⟨D0,A0,?_⟩
  change registeredAngleD U 0 x •
    ((actualRankA stationTime (w 0 x) (registeredAngleD U 0 x)).transpose*g₀ x*
      actualRankA stationTime (w 0 x) (registeredAngleD U 0 x))=_
  rw [D0] at A0 ⊢
  rw [A0,Matrix.transpose_one,one_mul,mul_one,one_smul]

theorem actual_angle_zero_pull (P : Two) :
    pullActualTwo (fun a i=>((1:R4) a i:ℂ)) P=P := by
  funext i j
  classical
  have e (a b : Ix) : ((1:R4) a b:ℂ)=(if a=b then 1 else 0) := by
    by_cases h : a=b <;> simp [Matrix.one_apply,h]
  simp only [pullActualTwo,e]
  simp [ite_mul]

theorem actual_angle_zero_first_second
    (g₀ : Cov2) (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (w : ℝ→SpaceTimeModel→V4) (x : SpaceTimeModel) (w0 : w 0 x=0) :
    registeredAngleFirst U Φ F H w 0 x=F x ∧ registeredAngleSecond U H w 0 x=0 := by
  obtain ⟨_,hA,_⟩ := actual_angle_zero_rankMetric g₀ U w x w0
  obtain ⟨hχ,hZ₁,hZ₂⟩ := actual_angle_zero_coefficients (U x) (Φ x) (F x) (H x)
  constructor
  · unfold registeredAngleFirst rankScaledField rankUnscaledField
    change scaleForm (star (chiAngle (U x) 0)) (pullActualTwo
      (fun a i=>(actualRankA stationTime (w 0 x) (registeredAngleD U 0 x) a i:ℂ))
      (writtenAngleZFirst (U x) (Φ x) (F x) (H x) 0))=_
    rw [hA,hχ,hZ₁,actual_angle_zero_pull,star_one]
    funext i j; exact one_mul _
  · unfold registeredAngleSecond rankScaledField rankUnscaledField
    change scaleForm (star (chiAngle (U x) 0)) (pullActualTwo
      (fun a i=>(actualRankA stationTime (w 0 x) (registeredAngleD U 0 x) a i:ℂ))
      (writtenAngleZSecond (U x) (H x) 0))=_
    rw [hA,hχ,hZ₂,actual_angle_zero_pull,star_one]
    funext i j; exact one_mul _

theorem actual_angle_zero_Einstein_residual
    (g₀ : Cov2) (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (w : ℝ→SpaceTimeModel→V4) (x : SpaceTimeModel) (w0 : ∀ᶠ y in 𝓝 x,w 0 y=0)
    (J : R4) (s : ℝ) (hs : s=1 ∨ s= -1)
    (hJ : IsUnit J.det) (hMet : g₀ x=J.transpose*ηLorentzFour*J) (hg : IsUnit (g₀ x).det)
    (hFs : skew (F x))
    (hFd : physicalPointDual (g₀ x) (complexReMatrix (F x)) s=complexImMatrix (F x))
    (hEinstein : ∀ i j,ricci g₀ x i j=2*emStress g₀ (readRealTwo F) x i j) :
    trueWrittenAngleResidual (registeredAngleMetric g₀ U w)
      (fun t=>registeredAngleFirst U Φ F H w t x) (fun t=>registeredAngleSecond U H w t x) x 0=0 := by
  have hMetric : registeredAngleMetric g₀ U w 0=ᶠ[𝓝 x] g₀ := w0.mono
    (fun y hy=>(actual_angle_zero_rankMetric g₀ U w y hy).2.2)
  have hQ := hMetric.self_of_nhds
  obtain ⟨hF,hH⟩ := actual_angle_zero_first_second g₀ U Φ F H w x w0.self_of_nhds
  have hS (i j : Ix) := actual_signed_dual_quadratic_source g₀ (readRealTwo F) x J s hs hJ hMet hg
    (F x) hFs hFd rfl i j
  ext b c
  unfold trueWrittenAngleResidual actualWrittenRicciMatrix
  rw [Matrix.sub_apply,Matrix.of_apply,actualTwoFieldSource_reads]
  change ricci (registeredAngleMetric g₀ U w 0) x b c-
    (sourcePair (fun i j=>((registeredAngleMetric g₀ U w 0 x)⁻¹ : R4) i j)
       (registeredAngleFirst U Φ F H w 0 x) (registeredAngleFirst U Φ F H w 0 x) b c+
     sourcePair (fun i j=>((registeredAngleMetric g₀ U w 0 x)⁻¹ : R4) i j)
       (registeredAngleSecond U H w 0 x) (registeredAngleSecond U H w 0 x) b c)=0
  rw [hF,hH,hQ,hS]
  have e : sourcePair (fun i j=>((g₀ x)⁻¹ : R4) i j) 0 0 b c=0 := by simp [sourcePair]
  rw [e,add_zero]
  -- Ricci requires the metric identity on a chart germ, not just at x.
  have hRic : ricci (registeredAngleMetric g₀ U w 0) x b c=ricci g₀ x b c := by
    have hLoc : ∀ᶠ y in 𝓝 x,∀ d a c,chartPartial (fun u=>registeredAngleMetric g₀ U w 0 u a c) y d=
        chartPartial (fun u=>g₀ u a c) y d := by
      obtain ⟨O,hO,hOpen,hxO⟩ := mem_nhds_iff.mp hMetric
      filter_upwards [hOpen.mem_nhds hxO] with y hy
      intro d a c
      have he : (fun u=>registeredAngleMetric g₀ U w 0 u a c)=ᶠ[𝓝 y] (fun u=>g₀ u a c) :=
        (show ∀ᶠ u in 𝓝 y,u∈O from hOpen.mem_nhds hy).mono
          (fun u hu=>congrArg (fun M : R4=>M a c) (hO hu))
      unfold chartPartial
      rw [he.fderiv_eq]
    have hΓ : ∀ᶠ y in 𝓝 x,∀ a i j,christoffel (registeredAngleMetric g₀ U w 0) y a i j=
        christoffel g₀ y a i j := by
      filter_upwards [hMetric,hLoc] with y hy hd
      intro a i j
      unfold christoffel
      simp only [hy,hd]
    have hDΓ (d a i j : Ix) :
        chartPartial (fun y=>christoffel (registeredAngleMetric g₀ U w 0) y a i j) x d=
        chartPartial (fun y=>christoffel g₀ y a i j) x d := by
      unfold chartPartial
      have e : (fun y=>christoffel (registeredAngleMetric g₀ U w 0) y a i j)=ᶠ[𝓝 x]
        (fun y=>christoffel g₀ y a i j) := hΓ.mono (fun _ hy=>hy a i j)
      rw [e.fderiv_eq]
    unfold ricci
    simp only [hDΓ,hΓ.self_of_nhds]
  rw [hRic,hEinstein,sub_self]

#print axioms actual_angle_zero_coefficients
#print axioms actual_angle_zero_rankMetric
#print axioms actual_angle_zero_first_second
#print axioms actual_angle_zero_Einstein_residual
end
end EMClassification.Tod3.StationaryTransform

