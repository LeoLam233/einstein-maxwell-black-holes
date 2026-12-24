import integration_tod3.StationaryRankPhysicalMaxwell

/-! One local genuine Maxwell consumer for the stationary rotation.
All hypotheses describe the original C,L contractions, the chosen
local primitive, or the original metric's duals. The conclusion is
the two production equations on the actual g' and the same ℱ'. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter Set
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_dChartTwo_congr {P Q : SpaceTimeModel→Two} {x : SpaceTimeModel}
    (h : P =ᶠ[𝓝 x] Q) : dChartTwo P x=dChartTwo Q x := by
  funext i j k
  have e : (fun y=>P y j k) =ᶠ[𝓝 x] (fun y=>Q y j k) :=
    h.mono (fun _ hEq=>congrArg (fun b : Two=>b j k) hEq)
  unfold dChartTwo dSlot
  rw [e.fderiv_eq]

theorem actual_adjusted_auxiliary_is_Maxwell
    (U : Set SpaceTimeModel) (hU : IsOpen U) (x : SpaceTimeModel) (hx : x∈U)
    (χ χbar V Φ : SpaceTimeModel→ℂ) (T w : SpaceTimeModel→V4) (D : SpaceTimeModel→ℝ)
    (g : Cov2) (L C Cbar : SpaceTimeModel→Two)
    (regχ : ∀ y∈U,DifferentiableAt ℝ χ y)
    (regχb : ∀ y∈U,DifferentiableAt ℝ χbar y)
    (regΦ : ∀ y∈U,ContDiffAt ℝ 2 Φ y)
    (regW : ∀ y∈U,∀ i,DifferentiableAt ℝ (fun z=>realToComplexSlot (w z) i) y)
    (regL : ∀ y∈U,∀ i j,DifferentiableAt ℝ (fun z=>L z i j) y)
    (regC : ∀ y∈U,∀ i j,DifferentiableAt ℝ (fun z=>C z i j) y)
    (quot : ∀ y∈U,V y=χ y*Φ y)
    (Dreg : ∀ y∈U,0<D y ∧ (D y:ℂ)=χbar y*χ y)
    (wT : ∀ y∈U,(∑ i,T y i*w y i)=1-D y)
    (hLor : ∀ y∈U,(g y).det<0)
    (Ls : ∀ y∈U,skew (L y)) (Cs : ∀ y∈U,skew (C y)) (bs : ∀ y∈U,skew (Cbar y))
    (Lc : dTwo (dChartTwo L x)=0) (Cc : dTwo (dChartTwo C x)=0)
    (wΘ : dOne (dChartOne (fun y=>realToComplexSlot (w y)) x)=thetaForm χ χbar C Cbar x)
    (cT : ∀ y∈U,iTwo (realToComplexSlot (T y)) (C y)=chartPotentialOne χ y)
    (bT : iTwo (realToComplexSlot (T x)) (Cbar x)=chartPotentialOne χbar x)
    (lT : ∀ y∈U,iTwo (realToComplexSlot (T y)) (L y)=chartPotentialOne V y)
    (Zopp : wedge22 (Cbar x) (subtractComplexField (L x) (C x) (Φ x))=0)
    (Zdual : ∀ y∈U,
       let Z := fun z=>subtractComplexField (L z) (C z) (Φ z)
       hodgeTwo g (readRealTwo Z) y=readImagTwo Z y ∧
       hodgeTwo g (readImagTwo Z) y= -(readRealTwo Z y)) :
    let Z := fun z=>subtractComplexField (L z) (C z) (Φ z)
    let F := readRealTwo (rankScaledField χbar T w D Z)
    (∀ i j k,exteriorDerivative F x i j k=0) ∧
    (∀ i j k,exteriorDerivative (hodgeTwo (transformedPhysicalMetric T w D g) F) x i j k=0) := by
  let Z := fun z=>subtractComplexField (L z) (C z) (Φ z)
  let P := fun y=>newField (χbar y) (Z y) (realToComplexSlot (w y)) (chartPotentialOne Φ y)
  have hΩ (y : SpaceTimeModel) (hy : y∈U) : V =ᶠ[𝓝 y] (fun z=>χ z*Φ z) :=
    (show ∀ᶠ z in 𝓝 y,z∈U from hU.mem_nhds hy).mono quot
  have hZ (y : SpaceTimeModel) (hy : y∈U) : skew (Z y) := by
    intro i j
    unfold Z subtractComplexField
    rw [Ls y hy i j,Cs y hy i j]
    ring
  have hV (y : SpaceTimeModel) (hy : y∈U) :
      ∀ i,iTwo (realToComplexSlot (T y)) (Z y) i=χ y*chartPotentialOne Φ y i :=
    actual_contraction_Z_for_chart_quotient χ V Φ C L (realToComplexSlot (T y)) y
      (regχ y hy) ((regΦ y hy).differentiableAt (by decide)) (hΩ y hy) (cT y hy) (lT y hy)
  have hpEq : rankScaledField χbar T w D Z =ᶠ[𝓝 x] P := by
    filter_upwards [(show ∀ᶠ y in 𝓝 x,y∈U from hU.mem_nhds hx)] with y hy
    exact actual_rankScaled_displayed_complex χ χbar T w D Z (chartPotentialOne Φ) y
      (Dreg y hy).1 (Dreg y hy).2 (hZ y hy) (hV y hy)
  have hpC : dTwo (dChartTwo P x)=0 :=
    actual_auxiliary_from_original_contractions χ χbar V Φ
      (fun y=>realToComplexSlot (w y)) (fun y=>realToComplexSlot (T y)) L C Cbar x
      (regL x hx) (regC x hx) (regχ x hx) (regχb x hx) (regΦ x hx) (hΩ x hx) (regW x hx)
      (Ls x hx) (Cs x hx) (bs x hx) Lc Cc wΘ (cT x hx) bT (lT x hx) Zopp
  have hpD (i j : Ix4) : DifferentiableAt ℝ (fun y=>P y i j) x := by
    have hh : DifferentiableAt ℝ (fun y=>Z y i j) x :=
      (regL x hx i j).sub (((regΦ x hx).differentiableAt (by decide)).mul (regC x hx i j))
    have hθ := chartPotentialOne_differentiable Φ x (regΦ x hx)
    exact ((regχb x hx).mul hh).add (((regW x hx i).mul (hθ j)).sub
      ((regW x hx j).mul (hθ i)))
  have hDiff (i j : Ix4) : DifferentiableAt ℝ (fun y=>rankScaledField χbar T w D Z y i j) x :=
    (hpD i j).congr_of_eventuallyEq
      (hpEq.mono (fun _ H=>congrArg (fun Q : Two=>Q i j) H))
  have hGerm : ∀ᶠ y in 𝓝 x,0<D y ∧ ((∑ i,T y i*w y i)=1-D y) ∧ (g y).det<0 ∧
      hodgeTwo g (readRealTwo Z) y=readImagTwo Z y ∧ hodgeTwo g (readImagTwo Z) y= -(readRealTwo Z y) :=
    (show ∀ᶠ y in 𝓝 x,y∈U from hU.mem_nhds hx).mono
      (fun y hy=>⟨(Dreg y hy).1,wT y hy,hLor y hy,Zdual y hy⟩)
  exact actual_rank_field_Physical_Maxwell χbar T w D g Z x hGerm hDiff
    ((actual_dChartTwo_congr hpEq).symm ▸ hpC)

#print axioms actual_dChartTwo_congr
#print axioms actual_adjusted_auxiliary_is_Maxwell
end
end EMClassification.Tod3.StationaryTransform

