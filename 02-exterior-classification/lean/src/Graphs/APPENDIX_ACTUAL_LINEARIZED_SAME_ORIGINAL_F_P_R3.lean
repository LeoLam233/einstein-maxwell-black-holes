import TOD4_GRAPH_APPENDIX_ACTUAL_SMOOTH_JET_CHAIN_R3
import TOD4_GRAPH_APPENDIX_ACTUAL_BOOTSTRAP_DIFF_WEAK

/-! The first derivative of the original C² graph solves
the real affine-in-(height,slope) differentiated flux law.
Its new leading coefficient is the same original F_p, at
the same u and Du, with no perturbation coefficient. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric ContinuousLinearMap
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

def actualGraphLinearizedFlux
    (F : ActualGraphFullJet→ℝ) (u : SpaceModel→ℝ) (i : Ix3)
    (J : ActualGraphFullJet) : ℝ :=
  fderiv ℝ F (actualGraphFullJetDisplay u J.1) (endUnitAxis i,J.2.1,J.2.2)

theorem actualGraph_linearized_original_same_principal
    (F : ActualGraphFullJet→ℝ) (u : SpaceModel→ℝ) (i j : Ix3) (J : ActualGraphFullJet)
    (d : DifferentiableAt ℝ (actualGraphLinearizedFlux F u i) J) :
    fderiv ℝ (actualGraphLinearizedFlux F u i) J (0,0,endUnitAxis j)=
      fderiv ℝ F (actualGraphFullJetDisplay u J.1) (0,0,endUnitAxis j) := by
  let q : ActualGraphFullJet := (0,0,endUnitAxis j)
  let D := fderiv ℝ F (actualGraphFullJetDisplay u J.1)
  let f := actualGraphLinearizedFlux F u i
  let A : ℝ→L[ℝ]ActualGraphFullJet := (ContinuousLinearMap.id ℝ ℝ).smulRight q
  have hA : HasDerivAt (fun t : ℝ=>J+t • q) q 0 := by
    have h : HasFDerivAt (fun t : ℝ=>J+t • q) A 0 := A.hasFDerivAt.const_add J
    simpa only [A,smulRight_apply,id_apply,one_smul] using h.hasDerivAt
  have d' : HasFDerivAt f (fderiv ℝ f J) (J+(0:ℝ) • q) := by
    simpa only [zero_smul,add_zero] using d.hasFDerivAt
  have x : HasDerivAt (fun t : ℝ=>f (J+t • q)) (fderiv ℝ f J q) 0 := by
    change HasDerivAt (f ∘ fun t : ℝ=>J+t • q) (fderiv ℝ f J q) 0
    exact d'.comp_hasDerivAt (0:ℝ) hA
  have y (t : ℝ) : f (J+t • q)=f J+t*D q := by
    have h0 : (J+t • q).1=J.1 := by simp [q]
    have h1 : (J+t • q).2.1=J.2.1 := by simp [q]
    have h2 : (J+t • q).2.2=J.2.2+t • endUnitAxis j := by rfl
    unfold f actualGraphLinearizedFlux
    rw [h0,h1,h2]
    change D (endUnitAxis i,J.2.1,J.2.2+t • endUnitAxis j)=_
    have T : (endUnitAxis i,J.2.1,J.2.2+t • endUnitAxis j)=
        (endUnitAxis i,J.2.1,J.2.2)+t • q := by
      ext <;> simp [q]
    rw [T,map_add,map_smul,smul_eq_mul]
  have z : HasDerivAt (fun t : ℝ=>f (J+t • q)) (D q) 0 := by
    rw [funext y]
    simpa only [one_mul,id_eq] using ((hasDerivAt_id (0:ℝ)).mul_const (D q)).const_add (f J)
  exact x.unique z

theorem actualGraph_C2_actual_axes_commute
    (u : SpaceModel→ℝ) (x : SpaceModel) (uC : ContDiffAt ℝ 2 u x) (i j : Ix3) :
    fderiv ℝ (fun y=>fderiv ℝ u y (endUnitAxis i)) x (endUnitAxis j)=
      fderiv ℝ (fun y=>fderiv ℝ u y (endUnitAxis j)) x (endUnitAxis i) := by
  have d : DifferentiableAt ℝ (fderiv ℝ u) x := (uC.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have E (k : Ix3) : fderiv ℝ (fun y=>fderiv ℝ u y (endUnitAxis k)) x=
      (ContinuousLinearMap.apply ℝ ℝ (endUnitAxis k)).comp (fderiv ℝ (fderiv ℝ u) x) :=
    ((ContinuousLinearMap.apply ℝ ℝ (endUnitAxis k)).hasFDerivAt.comp x d.hasFDerivAt).fderiv
  rw [E i,E j]
  exact (uC.isSymmSndFDerivAt (by simp)) (endUnitAxis j) (endUnitAxis i)

theorem actualGraph_true_linearized_flux_reads_derivative
    (F : ActualGraphFullJet→ℝ) (u : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3)
    (uC : ContDiffAt ℝ 2 u x) (dF : DifferentiableAt ℝ F (actualGraphFullJetDisplay u x)) :
    let v := fun y=>fderiv ℝ u y (endUnitAxis i)
    actualGraphLinearizedFlux F u i (actualGraphFullJetDisplay v x)=
      chartDirectional (endUnitAxis i) (F∘actualGraphFullJetDisplay u) x := by
  intro v
  have uD : DifferentiableAt ℝ u x := uC.differentiableAt (by decide)
  have d : DifferentiableAt ℝ (fderiv ℝ u) x := (uC.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  let D := fderiv ℝ F (actualGraphFullJetDisplay u x)
  have C := actualGraph_same_smooth_jet_chain F u x i dF uD d
  change D (endUnitAxis i,v x,horizonWrittenDualVector (fderiv ℝ v x))=_
  rw [actualGraph_fullJet_linear_three_slots]
  change _=fderiv ℝ (F∘actualGraphFullJetDisplay u) x (endUnitAxis i)
  rw [C]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  change fderiv ℝ v x ((EuclideanSpace.basisFun Ix3 ℝ) j)=_
  rw [←endUnitAxis_basis]
  exact actualGraph_C2_actual_axes_commute u x uC i j

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_linearized_original_same_principal
#print axioms EMClassification.Tod4.actualGraph_C2_actual_axes_commute
#print axioms EMClassification.Tod4.actualGraph_true_linearized_flux_reads_derivative
