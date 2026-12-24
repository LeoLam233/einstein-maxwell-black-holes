import TOD4_DEGENERATE_END_ACTUAL_NH_TAIL_RAISED_FIELD_READS
import TOD4_DEGENERATE_END_ACTUAL_NH_TRUE_SCREEN_MAXWELL_HODGE_R2
import TOD4_DEGENERATE_END_ACTUAL_NH_SMOOTH_SCREEN_READS_R2
import TOD4_DEGENERATE_END_ACTUAL_NH_NATIVE_RADIAL_TIME_RICCI_R3

/-! C30R near-horizon equations, obtained on the actual
stationary GNC from the same Einstein and source-free Maxwell
fields. The screen is the angular block of this metric. -/
namespace EMClassification.Tod4.ActualSmoothNHWrittenData
open Set Filter Function Matrix EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
variable {U : Set SpaceTimeModel} (P : ActualSmoothNHWrittenData U)

set_option maxHeartbeats 2800000 in
theorem actual_same_sourcefree_electrovac_produces_near_horizon_screen_equations
    (o : IsOpen U) (x : SpaceTimeModel) (X : x∈U) (r : axisRead 1 x=0)
    (Einstein : ∀ i j,ricci P.metric x i j=2*emStress P.metric P.field x i j)
    (Maxwell : ∀ i j k,exteriorDerivative (hodgeTwo P.metric P.field) x i j k=0) :
    let Q := actualNHScreenElectromagneticPotential P.ψ P.a P.b P.c P.ζ x
    let h := fun j=>actualNHScreenOneForm P.h₁ P.h₂ j x
    let dψ := fun j=>chartPartial P.ψ x (actualNHScreenIx j)
    let dβ := fun j=>chartPartial (actualNHScreenPhysicalMagnetism P.a P.b P.c P.ζ) x (actualNHScreenIx j)
    let β := actualNHScreenPhysicalMagnetism P.a P.b P.c P.ζ x
    (∀ i j,actualNHNativeScreenRicci P.a P.b P.c x i j=h i*h j/2-
      actualNHScreenSymmetricCovDerivative P.h₁ P.h₂ P.a P.b P.c x i j+Q*actualNHScreenCov P.a P.b P.c x i j) ∧
    (P.ellV x=actualNHScreenNormSquared P.h₁ P.h₂ P.a P.b P.c x/2-
      actualNHScreenDivergenceRaisedH P.h₁ P.h₂ P.a P.b P.c x/2-Q) ∧
    actualNHScreenPhysicalHodge P.a P.b P.c x (dβ-β • h)=dψ-P.ψ x • h := by
  intro Q h dψ dβ β
  have nx : U∈𝓝 x := o.mem_nhds X
  have nxE : ∀ᶠ y in 𝓝 x,y∈U := nx
  have hp : ∀ᶠ y in 𝓝 x,0<gncScreenDet (P.a y) (P.b y) (P.c y) :=
    nxE.mono (fun _ Y=>P.positive _ Y)
  have det : ∀ᶠ y in 𝓝 x,(P.metric y).det<0 := nxE.mono (fun _ Y=>P.metric_lorentz_det _ Y)
  have Chr (i j k : Ix4) : DifferentiableAt ℝ (fun y=>christoffel P.metric y i j k) x :=
    ((actual_chartWrittenChristoffel_smooth P.metric U o P.metric_smooth
      (fun y Y=>(P.metric_lorentz_det y Y).ne) i j k).contDiffAt nx).differentiableAt (by simp)
  have gl (y : SpaceTimeModel) (Y : y∈U) : DifferentiableAt ℝ P.ellV y :=
    (P.ellC.contDiffAt (o.mem_nhds Y)).differentiableAt (by simp)
  have tn (y : SpaceTimeModel) (Y : y∈U) (i j : Fin 2) :
      chartPartial (fun z=>actualNHScreenCov P.a P.b P.c z i j) y 0=0 := by
    rw [←actualNH_same_written_screen_equals_native_block P.ellV P.h₁ P.h₂ P.a P.b P.c]
    exact P.metric_time_partial_zero o y Y _ _
  have rn (y : SpaceTimeModel) (Y : y∈U) (i j : Fin 2) :
      chartPartial (fun z=>actualNHScreenCov P.a P.b P.c z i j) y 1=0 := by
    have a := (P.radial y Y).2.2.2.1
    have b := (P.radial y Y).2.2.2.2.1
    have c := (P.radial y Y).2.2.2.2.2
    fin_cases i <;> fin_cases j <;> first | exact a | exact b | exact c
  have leaf := actualNH_same_physical_Maxwell_sheet_stress P.ellV P.h₁ P.h₂ P.a P.b P.c P.ψ P.ζ x r (P.positive x X)
  refine ⟨?_,?_,?_⟩
  · intro i j
    have P' := actualNH_true_screen_Ricci_on_same_sheet P.ellV P.h₁ P.h₂ P.a P.b P.c x i j r
      (nxE.mono (fun y Y=>⟨(P.positive y Y).ne',
        (fun k=>((P.screen_h_smooth k).contDiffAt (o.mem_nhds Y)).differentiableAt (by simp)),tn y Y,rn y Y⟩))
      (gl x X) (((P.screen_symmetric_h_derivative_smooth o i j).contDiffAt nx).differentiableAt (by simp))
      (fun k=>Chr k (actualNHScreenIx i) k)
    have E := (Einstein (actualNHScreenIx i) (actualNHScreenIx j)).trans (leaf.1 i j)
    change ricci P.metric x _ _=_ at P'
    rw [E] at P'
    change _=actualNHScreenOneForm P.h₁ P.h₂ i x*actualNHScreenOneForm P.h₁ P.h₂ j x/2-_+_
    linarith only [P']
  · have rad := P.radial x X
    have C : ∀ᶠ y in 𝓝 x,gncScreenDet (P.a y) (P.b y) (P.c y)≠0 ∧
        DifferentiableAt ℝ P.ellV y ∧ DifferentiableAt ℝ P.h₁ y ∧ DifferentiableAt ℝ P.h₂ y ∧
        chartPartial P.ellV y 1=0 ∧ chartPartial P.h₁ y 1=0 ∧ chartPartial P.h₂ y 1=0 := nxE.mono (fun y Y=>
      ⟨(P.positive y Y).ne',gl y Y,(P.h₁C.contDiffAt (o.mem_nhds Y)).differentiableAt (by simp),
        (P.h₂C.contDiffAt (o.mem_nhds Y)).differentiableAt (by simp),
        (P.radial y Y).1,(P.radial y Y).2.1,(P.radial y Y).2.2.1⟩)
    have nD : DifferentiableAt ℝ (actualNHScreenNormSquared P.h₁ P.h₂ P.a P.b P.c) x :=
      (P.screen_h_norm_smooth.contDiffAt nx).differentiableAt (by simp)
    have nD' : DifferentiableAt ℝ (fun y=>actualNHScreenNormSquared P.h₁ P.h₂ P.a P.b P.c y/(2:ℝ)) x :=
      by simpa only [div_eq_mul_inv] using nD.mul_const ((2:ℝ)⁻¹)
    have S : DifferentiableAt ℝ (fun y=>P.ellV y-actualNHScreenNormSquared P.h₁ P.h₂ P.a P.b P.c y/2) x :=
      (gl x X).sub nD'
    have P' := actualNH_true_radial_time_Ricci_on_same_sheet P.ellV P.h₁ P.h₂ P.a P.b P.c x r C S
      (fun j=>((P.screen_h_raised_smooth j).contDiffAt nx).differentiableAt (by simp))
      (nxE.mono (fun y Y=>P.metric_time_partial_zero o y Y)) (fun k=>Chr k 0 k)
      rad.2.2.2.1 rad.2.2.2.2.1 rad.2.2.2.2.2
    have E : ricci P.metric x 0 1= -Q := (Einstein 0 1).trans leaf.2
    change ricci P.metric x 0 1=_ at P'
    rw [E] at P'
    linarith only [P']
  · have Gx : MetricJetAt P.metric x := fun i j=>
      ((P.metric_smooth i j).contDiffAt nx).differentiableAt (by simp)
    have sym : (P.metric x).transpose=P.metric x := Matrix.ext (fun i j=>
      actualNH_written_metric_is_symmetric P.ellV P.h₁ P.h₂ P.a P.b P.c x j i)
    have JD (i j : Ix4) : DifferentiableAt ℝ (fun y=>raiseTwo P.metric P.field y i j) x :=
      ((P.field_raised_smooth o i j).contDiffAt nx).differentiableAt (by simp)
    have con (i : Fin 2) := actualNH_same_Maxwell_closed_star_gives_densitized_raised_conservation P.metric P.field x
      (actualNHScreenIx i) Gx sym (P.metric_lorentz_det x X) det JD
      (Eventually.of_forall P.field_raised_skew) Maxwell
    have screen (i : Fin 2) := actualNH_true_screen_Maxwell_conservation_at_sheet
      P.ellV P.h₁ P.h₂ P.a P.b P.c P.ψ P.ζ x i r hp
      (((P.weighted_radial_Maxwell_coefficient_smooth o i).contDiffAt nx).differentiableAt (by simp)) (con i)
    exact actualNH_true_signed_screen_Maxwell_hodge_from_raised_conservation
      P.h₁ P.h₂ P.a P.b P.c P.ψ P.ζ x (P.positive x X)
      ((P.screen_magnetic_scalar_smooth.contDiffAt nx).differentiableAt (by simp)) screen

end
end EMClassification.Tod4.ActualSmoothNHWrittenData

#print axioms EMClassification.Tod4.ActualSmoothNHWrittenData.actual_same_sourcefree_electrovac_produces_near_horizon_screen_equations
