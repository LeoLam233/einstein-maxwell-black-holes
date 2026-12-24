import TOD4_GRAPH_ACTUAL_OUTER_SMALL_HEIGHT_TRUE_SECANT_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_QUASILINEAR_NONDIVERG_DENSITY

/-! The small stationary graph estimates must not first
differentiate a slope-dependent secant principal matrix.
The true nondivergence principal matrix uses F_p(x,Du)
and the drift is the slope secant of the fixed x-partials
of F. In particular before the Hessian bound both depend
only on the already controlled first jet. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace ContinuousLinearMap
open Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

def actualGraphStationaryJetProject : ActualGraphFullJet→L[ℝ](SpaceModel×SpaceModel) :=
  (ContinuousLinearMap.fst ℝ SpaceModel (ℝ×SpaceModel)).prod
    ((ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp (ContinuousLinearMap.snd ℝ SpaceModel (ℝ×SpaceModel)))

def actualGraphOuterFixedXFluxDivergence
    (F : Ix3→SpaceModel×SpaceModel→ℝ) (r : SpaceModel×SpaceModel) : ℝ :=
  ∑ i : Ix3,fderiv ℝ (F i) r (endUnitAxis i,0)

def actualGraphOuterActualSlopePrincipal
    (F : Ix3→SpaceModel×SpaceModel→ℝ) (u : SpaceModel→ℝ)
    (x : SpaceModel) : Matrix Ix3 Ix3 ℝ :=
  fun i j=>fderiv ℝ (F i) (x,actualGraphSpatialLiftSlope u x) (0,endUnitAxis j)

def actualGraphOuterActualFirstJetDrift
    (F : Ix3→SpaceModel×SpaceModel→ℝ) (u : SpaceModel→ℝ)
    (j : Ix3) (x : SpaceModel) : ℝ :=
  actualGraphOuterSlopeSecantMatrix (fun _=>actualGraphOuterFixedXFluxDivergence F)
    (actualGraphSpatialLiftSlope u) x 0 j

theorem actualGraph_outer_actual_stationary_flux_true_classical_chain
    (F : Ix3→SpaceModel×SpaceModel→ℝ) (u : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3)
    (F₁ : DifferentiableAt ℝ (F i) (x,actualGraphSpatialLiftSlope u x))
    (U : DifferentiableAt ℝ u x) (U₂ : DifferentiableAt ℝ (fderiv ℝ u) x) :
    graphDir (endUnitAxis i) (fun y=>F i (y,actualGraphSpatialLiftSlope u y)) x=
      fderiv ℝ (F i) (x,actualGraphSpatialLiftSlope u x) (endUnitAxis i,0)+
      ∑ j : Ix3,actualGraphOuterActualSlopePrincipal F u x i j*graphCoreHessian u x i j := by
  let P := actualGraphStationaryJetProject
  let K := F i ∘ P
  let J := actualGraphFullJetDisplay u
  have d : HasFDerivAt K ((fderiv ℝ (F i) (x,actualGraphSpatialLiftSlope u x)).comp P) (J x) :=
    F₁.hasFDerivAt.comp (J x) P.hasFDerivAt
  have c := actualGraph_same_smooth_jet_chain K u x i d.differentiableAt U U₂
  change fderiv ℝ (K∘J) x (endUnitAxis i)=_ at c
  rw [d.fderiv] at c
  change graphDir (endUnitAxis i) (fun y=>F i (y,actualGraphSpatialLiftSlope u y)) x=
    fderiv ℝ (F i) (x,actualGraphSpatialLiftSlope u x) (endUnitAxis i,0)+
      fderiv ℝ u x (endUnitAxis i)*fderiv ℝ (F i) (x,actualGraphSpatialLiftSlope u x) 0+
      ∑ j : Ix3,fderiv ℝ (F i) (x,actualGraphSpatialLiftSlope u x) (0,endUnitAxis j)*graphCoreHessian u x i j at c
  simpa only [map_zero,mul_zero,add_zero,actualGraphOuterActualSlopePrincipal] using c

set_option maxHeartbeats 1300000 in
theorem actualGraph_outer_true_nonderivative_drift_from_same_stationary_equation
    (U : Set SpaceModel) (Uo : IsOpen U) (O : Set (SpaceModel×SpaceModel)) (Oo : IsOpen O)
    (F : Ix3→SpaceModel×SpaceModel→ℝ) (FC : ∀ i,ContDiffOn ℝ 2 (F i) O)
    (u : SpaceModel→ℝ) (uc : ContDiffOn ℝ 2 u U)
    (chord : ∀ x∈U,∀ s∈Icc (0:ℝ) 1,(x,s • actualGraphSpatialLiftSlope u x)∈O)
    (physical : ∀ x∈U,∑ i : Ix3,
      graphDir (endUnitAxis i) (fun y=>F i (y,actualGraphSpatialLiftSlope u y)) x=0) :
    EqOn (actualNewtonMatrixContraction (actualGraphOuterActualSlopePrincipal F u) (graphCoreHessian u))
      (actualGraphDriftCorrectedLoad (fun x=> -actualGraphOuterFixedXFluxDivergence F (x,0))
        (actualGraphOuterActualFirstJetDrift F u) u) U := by
  let p := actualGraphSpatialLiftSlope u
  let G := actualGraphOuterFixedXFluxDivergence F
  let A := actualGraphOuterActualSlopePrincipal F u
  let B := actualGraphOuterActualFirstJetDrift F u
  have H (i : Ix3) : ContDiffOn ℝ 1 (fun r=>fderiv ℝ (F i) r (endUnitAxis i,0)) O :=
    ((FC i).fderiv_of_isOpen Oo (m:=1) (by norm_num)).clm_apply contDiffOn_const
  have GC : ContDiffOn ℝ 1 G O := by
    unfold G actualGraphOuterFixedXFluxDivergence
    simp only [Fin.sum_univ_three]
    exact ((H 0).add (H 1)).add (H 2)
  intro x X
  have UX := (uc x X).contDiffAt (Uo.mem_nhds X)
  have Du := (UX.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have Xp : (x,p x)∈O := by
    simpa only [one_smul] using chord x X 1 ⟨zero_le_one,le_rfl⟩
  have Rd (i : Ix3) := actualGraph_outer_actual_stationary_flux_true_classical_chain F u x i
    (((FC i (x,p x) Xp).contDiffAt (Oo.mem_nhds Xp)).differentiableAt (by norm_num))
    (UX.differentiableAt (by norm_num)) Du
  have C := physical x X
  simp_rw [Rd,Finset.sum_add_distrib] at C
  change G (x,p x)+actualNewtonMatrixContraction A (graphCoreHessian u) x=0 at C
  have S := actualGraph_outer_slope_secant_uses_original_height_axes (fun _=>G) u O Oo
    (fun _=>GC) x (chord x X) 0
  change G (x,p x)-G (x,0)=∑ j : Ix3,B j x*graphDir (endUnitAxis j) u x at S
  change actualNewtonMatrixContraction A (graphCoreHessian u) x=
    -G (x,0)-(∑ j : Ix3,B j x*graphDir (endUnitAxis j) u x)
  linarith only [C,S]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_outer_actual_stationary_flux_true_classical_chain
#print axioms EMClassification.Tod4.actualGraph_outer_true_nonderivative_drift_from_same_stationary_equation
