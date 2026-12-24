import C30RTod5OnePhysicalMeasuredAngularAtlasMakesItsFiniteActualL2PartitionAndBothNativeMapsInTheSameSquaresR2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace EMClassification.Tod4
open Set Function Filter MeasureTheory Topology
open scoped ENNReal Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "ν" => actualNHScreenSquareMeasure 0 0

variable {Y:Type*} [TopologicalSpace Y][T2Space Y][CompactSpace Y][SecondCountableTopology Y]
 [MeasurableSpace Y][BorelSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]

/-- The weak energy in one square is integrated against the same actual
area as before partitioning. Only the cutoff is confined to the square;
the scalar pairing is allowed to belong to the entire physical carrier. -/
theorem c30rTod5_the_literal_native_area_density_returns_the_same_cutoff_pairing_on_the_original_surface
    (B:ActualOriginalAngleMetricAtlas Y)(μ:Measure Y)
    (i:Y)(S:C30RTod5MeasuredTrialSquare B μ i)
    (read:Measure.map S.q (μ.restrict S.e.source)=
       (((volume:Measure ℝ).prod volume).withDensity (fun z=>ENNReal.ofReal (S.density z))).restrict S.e.target)
    (χ F:Y→ℝ)(Cm:Measurable χ)(Fm:Measurable F)(cut:∀x,x∉S.V→χ x=0) :
    (∫ z,S.density z*(χ (S.e.symm z)*F (S.e.symm z)) ∂ν)=∫ x,χ x*F x ∂μ := by
  classical
  let J:=actualNHScreenSquare 0 0
  let K:=Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1
  let d:=fun z:Ω=>ENNReal.ofReal (S.density z)
  let g:=fun x=>χ x*F x
  have gm:Measurable g:=Cm.mul Fm
  have Jm:MeasurableSet J:=actualNH_screen_square_measurable 0 0
  have JK:J⊆K:=by
    intro z Z
    exact ⟨⟨Z.1.1.le,by simpa using Z.1.2⟩,⟨Z.2.1.le,by simpa using Z.2.2⟩⟩
  have Je:J⊆S.e.target:=JK.trans S.box
  have eqV:S.V=S.e.source∩S.q⁻¹'J:=by
    rw [S.openNative]
    ext y
    constructor
    · rintro ⟨ys,yj⟩
      exact ⟨ys,show S.q y∈J by rw [S.qRead y ys];exact yj⟩
    · rintro ⟨ys,yj⟩
      exact ⟨ys,show S.e y∈J by rw [←S.qRead y ys];exact yj⟩
  have w:Measure.map S.q (μ.restrict S.V)=(ν).withDensity d:=by
    have mapCut:Measure.map S.q (μ.restrict S.V)=
      (Measure.map S.q (μ.restrict S.e.source)).restrict J:=by
      ext A Am
      rw [eqV,Measure.map_apply S.qm Am,Measure.restrict_apply (S.qm Am),
        Measure.restrict_apply Am,Measure.map_apply S.qm (Am.inter Jm),
        Measure.restrict_apply (S.qm (Am.inter Jm))]
      congr 1
      ext x
      simp [J,and_left_comm,and_comm]
    rw [mapCut,read,Measure.restrict_restrict Jm,inter_eq_left.mpr Je,restrict_withDensity Jm]
    rfl
  have dM:AEMeasurable d ν:=
    ((ENNReal.continuous_ofReal.comp_continuousOn S.densityCont).mono JK).aemeasurable Jm
  have db:∀ᵐ z ∂ν,z∈J:=ae_restrict_mem Jm
  have inv:∀ x∈S.V,S.back (S.q x)=x:=by
    intro x hx
    have X:=S.openNative ▸ hx
    rw [S.qRead x X.1,S.bRead _ (S.e.map_source X.1),S.e.left_inv X.1]
  have gi:S.V.indicator g=g:=by
    funext x
    by_cases hx:x∈S.V
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      exact (show g x=0 by simp [g,cut x hx]).symm
  calc
    _=(∫ z,(d z).toReal • g (S.back z) ∂ν):=by
      apply integral_congr_ae
      filter_upwards [db] with z hz
      rw [S.bRead z (Je hz),ENNReal.toReal_ofReal (S.densityPos z (JK hz)).le]
      rfl
    _=(∫ z,g (S.back z) ∂(ν).withDensity d):=
      (integral_withDensity_eq_integral_toReal_smul₀ dM
        (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top)) _).symm
    _=(∫ x,g x ∂μ.restrict S.V):=by
      rw [←w]
      change (∫ z,(g∘S.back) z ∂Measure.map S.q (μ.restrict S.V))=_
      rw [integral_map S.qm.aemeasurable (gm.comp S.bm).aestronglyMeasurable]
      apply integral_congr_ae
      exact (ae_restrict_mem S.vm).mono (fun x X=>congrArg g (inv x X))
    _=_:=by rw [←integral_indicator S.vm,gi]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_literal_native_area_density_returns_the_same_cutoff_pairing_on_the_original_surface