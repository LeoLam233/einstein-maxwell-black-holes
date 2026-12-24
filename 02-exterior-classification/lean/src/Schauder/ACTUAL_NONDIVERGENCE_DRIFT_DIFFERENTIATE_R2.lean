import integration_tod3.RestActualOrdinaryRemainderInterior

/-! Differentiate the actual classical nondivergence graph row
once. The same principal matrix and original drift survive
on the differentiated height; only genuine coefficient
derivatives enter the new scalar load. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open EMClassification.Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section

def actualGraphSameDerivativeLoad
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (b : Ix3→SpaceModel→ℝ)
    (u f : SpaceModel→ℝ) (k : Ix3) (x : SpaceModel) : ℝ :=
  graphDir (endUnitAxis k) f x-
    (∑ i : Ix3,∑ j : Ix3,graphDir (endUnitAxis k) (fun y=>A y i j) x*graphCoreHessian u x i j)-
    ∑ i : Ix3,graphDir (endUnitAxis k) (b i) x*graphDir (endUnitAxis i) u x

private theorem actualGraph_same_dir_sum
    (f : Ix3→SpaceModel→ℝ) (x d : SpaceModel) (F : ∀ i,DifferentiableAt ℝ (f i) x) :
    graphDir d (fun y=>∑ i : Ix3,f i y) x=∑ i : Ix3,graphDir d (f i) x := by
  change fderiv ℝ (fun y=>∑ i : Ix3,f i y) x d=_
  rw [fderiv_fun_sum (fun i _=>F i),_root_.sum_apply]
  rfl

private theorem actualGraph_same_dir_product
    (a b : SpaceModel→ℝ) (x d : SpaceModel)
    (A : DifferentiableAt ℝ a x) (B : DifferentiableAt ℝ b x) :
    graphDir d (fun y=>a y*b y) x=
      graphDir d a x*b x+a x*graphDir d b x := by
  change fderiv ℝ (fun y=>a y*b y) x d=_
  have e := (A.hasFDerivAt.mul B.hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>a y*b y) x=_ at e
  rw [e,_root_.add_apply,_root_.smul_apply,_root_.smul_apply]
  change a x*graphDir d b x+b x*graphDir d a x=_
  ring

theorem actualGraph_same_written_drift_equation_differentiates
    (U : Set SpaceModel) (o : IsOpen U) (A : SpaceModel→Matrix Ix3 Ix3 ℝ)
    (b : Ix3→SpaceModel→ℝ) (u f : SpaceModel→ℝ) (k : Ix3)
    (uc : ContDiffOn ℝ ∞ u U) (ac : ∀ i j,ContDiffOn ℝ 1 (fun y=>A y i j) U)
    (bc : ∀ i,ContDiffOn ℝ 1 (b i) U) (fc : ContDiffOn ℝ 1 f U)
    (eq : EqOn (actualNewtonMatrixContraction A (graphCoreHessian u)) (actualGraphDriftCorrectedLoad f b u) U) :
    EqOn (actualNewtonMatrixContraction A (graphCoreHessian (graphDir (endUnitAxis k) u)))
      (actualGraphDriftCorrectedLoad (actualGraphSameDerivativeLoad A b u f k) b (graphDir (endUnitAxis k) u)) U := by
  intro x X
  let e := endUnitAxis k
  let H := fun (i j : Ix3) y=>A y i j*graphCoreHessian u y i j
  let B := fun (i : Ix3) y=>b i y*graphDir (endUnitAxis i) u y
  have dd (I : List Ix3) : DifferentiableAt ℝ (restTrueCartesianIterated I u) x :=
    ((rest_actual_repeated_Cartesian_smooth_on_open U o u uc I).contDiffAt (o.mem_nhds X)).differentiableAt (by simp)
  have AH (i j : Ix3) : DifferentiableAt ℝ (fun y=>A y i j) x :=
    ((ac i j).contDiffAt (o.mem_nhds X)).differentiableAt one_ne_zero
  have BD (i : Ix3) : DifferentiableAt ℝ (b i) x :=
    ((bc i).contDiffAt (o.mem_nhds X)).differentiableAt one_ne_zero
  have FD : DifferentiableAt ℝ f x := (fc.contDiffAt (o.mem_nhds X)).differentiableAt one_ne_zero
  have hS (i j : Ix3) : DifferentiableAt ℝ (H i j) x := (AH i j).mul (dd [i,j])
  have bS (i : Ix3) : DifferentiableAt ℝ (B i) x := (BD i).mul (dd [i])
  have Q : (fun y=>∑ i : Ix3,∑ j : Ix3,H i j y)=ᶠ[𝓝 x]
      (fun y=>f y-∑ i : Ix3,B i y) := (o.eventually_mem X).mono (fun _ Y=>eq Y)
  have P : graphDir e (fun y=>∑ i : Ix3,∑ j : Ix3,H i j y) x=
      graphDir e (fun y=>f y-∑ i : Ix3,B i y) x :=
    congrArg (fun z : SpaceModel→L[ℝ]ℝ=>z e) Q.fderiv_eq
  have hs (i j : Ix3) :
      graphDir e (H i j) x=
      graphDir e (fun y=>A y i j) x*graphCoreHessian u x i j+
        A x i j*graphCoreHessian (graphDir e u) x i j := by
    have W : graphDir e (fun y=>graphCoreHessian u y i j) x=
        graphCoreHessian (graphDir e u) x i j := by
      change restTrueCartesianIterated ([k]++[i,j]) u x=
        restTrueCartesianIterated ([i,j]++[k]) u x
      exact rest_actual_Cartesian_word_perm_physically_smooth U o u uc List.perm_append_comm X
    have D : DifferentiableAt ℝ (fun y=>graphCoreHessian u y i j) x := dd [i,j]
    unfold H
    rw [actualGraph_same_dir_product _ _ x e (AH i j) D,W]
  have bs (i : Ix3) :
      graphDir e (B i) x=graphDir e (b i) x*graphDir (endUnitAxis i) u x+
        b i x*graphDir (endUnitAxis i) (graphDir e u) x := by
    have W : graphDir e (graphDir (endUnitAxis i) u) x=
        graphDir (endUnitAxis i) (graphDir e u) x := by
      change restTrueCartesianIterated ([k]++[i]) u x=restTrueCartesianIterated ([i]++[k]) u x
      exact rest_actual_Cartesian_word_perm_physically_smooth U o u uc List.perm_append_comm X
    have D : DifferentiableAt ℝ (graphDir (endUnitAxis i) u) x := dd [i]
    unfold B
    rw [actualGraph_same_dir_product _ _ x e (BD i) D,W]
  have ms : graphDir e (fun y=>f y-∑ i : Ix3,B i y) x=
      graphDir e f x-graphDir e (fun y=>∑ i : Ix3,B i y) x := by
    have D : DifferentiableAt ℝ (fun y=>∑ i : Ix3,B i y) x :=
      DifferentiableAt.fun_sum (fun i _=>bS i)
    change fderiv ℝ (fun y=>f y-∑ i : Ix3,B i y) x e=_
    have E := (FD.hasFDerivAt.sub D.hasFDerivAt).fderiv
    change fderiv ℝ (fun y=>f y-∑ i : Ix3,B i y) x=_ at E
    rw [E,_root_.sub_apply]
    rfl
  rw [actualGraph_same_dir_sum _ x e (fun i=>DifferentiableAt.fun_sum (fun j _=>hS i j)),ms,
    actualGraph_same_dir_sum _ x e bS] at P
  have row (i : Ix3) : graphDir e (fun y=>∑ j : Ix3,H i j y) x=∑ j : Ix3,graphDir e (H i j) x :=
    actualGraph_same_dir_sum (H i) x e (hS i)
  simp_rw [row,hs,bs,Finset.sum_add_distrib] at P
  unfold actualNewtonMatrixContraction actualGraphDriftCorrectedLoad actualGraphSameDerivativeLoad
  exact (by linarith only [P])

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_written_drift_equation_differentiates
