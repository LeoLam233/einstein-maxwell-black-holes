import TOD4_GRAPH_APPENDIX_ACTUAL_LINEARIZED_LOCAL_REGULAR
import TOD4_GRAPH_APPENDIX_ACTUAL_BOOTSTRAP_DIFF_WEAK

/-! Bootstrapping the actual affine-in-slope horizon weak law.
Every list of original coordinate axes differentiates the
same equation with the same leading matrix A, at every order. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

def actualGraphAxisDerivative (i : Ix3) (f : SpaceModel→ℝ) : SpaceModel→ℝ :=
  chartDirectional (endUnitAxis i) f

def actualGraphIteratedAxisDerivative : List Ix3→(SpaceModel→ℝ)→SpaceModel→ℝ
  | [],u=>u
  | k::I,u=>actualGraphAxisDerivative k (actualGraphIteratedAxisDerivative I u)

def actualGraphOriginalAffineRow
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (C : Ix3→SpaceModel→ℝ)
    (u : SpaceModel→ℝ) (i : Ix3) (x : SpaceModel) : ℝ :=
  (∑ j : Ix3,A x i j*actualGraphAxisDerivative j u x)+C i x

def actualGraphIteratedAffineLower
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (C : Ix3→SpaceModel→ℝ) (u : SpaceModel→ℝ) :
    List Ix3→Ix3→SpaceModel→ℝ
  | [],i=>C i
  | k::I,i=>fun x=>actualGraphAxisDerivative k (actualGraphIteratedAffineLower A C u I i) x+
    ∑ j : Ix3,actualGraphAxisDerivative k (fun y=>A y i j) x*
      actualGraphAxisDerivative j (actualGraphIteratedAxisDerivative I u) x

theorem actualGraph_axis_derivative_local_regular
    (U : Set SpaceModel) (o : IsOpen U) (i : Ix3) (f : SpaceModel→ℝ) (k : WithTop ENat)
    (fc : ContDiffOn ℝ (k+1) f U) :
    ContDiffOn ℝ k (actualGraphAxisDerivative i f) U :=
  (fc.fderiv_of_isOpen o (m:=k) le_rfl).clm_apply contDiffOn_const

theorem actualGraph_affine_same_row_derivative
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (C : Ix3→SpaceModel→ℝ)
    (u : SpaceModel→ℝ) (x : SpaceModel) (i k : Ix3)
    (U : ContDiffAt ℝ 2 u x)
    (a : ∀ j,DifferentiableAt ℝ (fun y=>A y i j) x)
    (c : DifferentiableAt ℝ (C i) x) :
    actualGraphAxisDerivative k (actualGraphOriginalAffineRow A C u i) x=
      actualGraphOriginalAffineRow A
        (fun i y=>actualGraphAxisDerivative k (C i) y+
          ∑ j : Ix3,actualGraphAxisDerivative k (fun x=>A x i j) y*actualGraphAxisDerivative j u y)
        (actualGraphAxisDerivative k u) i x := by
  let f := fun (j : Ix3) y=>A y i j*actualGraphAxisDerivative j u y
  have uD (j : Ix3) : DifferentiableAt ℝ (actualGraphAxisDerivative j u) x :=
    (((U.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const)).differentiableAt one_ne_zero
  have fd (j : Ix3) : DifferentiableAt ℝ (f j) x := (a j).mul (uD j)
  have sf : DifferentiableAt ℝ (fun y=>∑ j : Ix3,f j y) x :=
    DifferentiableAt.fun_sum (u:=Finset.univ) (fun j _=>fd j)
  change (fderiv ℝ ((fun y=>∑ j : Ix3,f j y)+C i) x) (endUnitAxis k)=_
  rw [fderiv_add sf c,fderiv_fun_sum (fun j _=>fd j),_root_.add_apply,_root_.sum_apply]
  have R (j : Ix3) : (fderiv ℝ (f j) x) (endUnitAxis k)=
      (actualGraphAxisDerivative k (fun y=>A y i j) x)*actualGraphAxisDerivative j u x+
      A x i j*actualGraphAxisDerivative j (actualGraphAxisDerivative k u) x := by
    change (fderiv ℝ ((fun y=>A y i j)*actualGraphAxisDerivative j u) x) (endUnitAxis k)=_
    rw [fderiv_mul (a j) (uD j),_root_.add_apply,
      _root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul]
    have e := actualGraph_C2_actual_axes_commute u x U j k
    change A x i j*chartDirectional (endUnitAxis k) (actualGraphAxisDerivative j u) x+_ = _
    rw [show chartDirectional (endUnitAxis k) (actualGraphAxisDerivative j u) x=
      actualGraphAxisDerivative j (actualGraphAxisDerivative k u) x from e]
    unfold actualGraphAxisDerivative chartDirectional
    ring
  simp_rw [R,Finset.sum_add_distrib]
  unfold actualGraphOriginalAffineRow actualGraphAxisDerivative chartDirectional
  ring

theorem actualGraph_weak_zero_of_same_local_flux
    (Ω : Opens SpaceModel) (F F' : Ix3→SpaceModel→ℝ)
    (e : ∀ i,EqOn (F i) (F' i) Ω)
    (a : ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>F i y) (fun _=>0) φ x)=0) :
    ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>F' i y) (fun _=>0) φ x)=0 := by
  intro φ hφ
  have h : ∀ x,stationaryGraphWeakIntegrand (fun y i=>F' i y) (fun _=>0) φ x=
      stationaryGraphWeakIntegrand (fun y i=>F i y) (fun _=>0) φ x := by
    intro x
    unfold stationaryGraphWeakIntegrand
    by_cases hx : x∈Ω
    · simp_rw [←e _ hx]
    · have q : fderiv ℝ φ x=0 :=
        fderiv_of_notMem_tsupport ℝ (fun p=>hx (hφ.2.2 p))
      simp [q]
  rw [funext h]
  exact a φ hφ

theorem actualGraph_original_affine_weak_differentiates
    (Ω : Opens SpaceModel) (A : SpaceModel→Matrix Ix3 Ix3 ℝ)
    (C : Ix3→SpaceModel→ℝ) (u : SpaceModel→ℝ) (k : Ix3)
    (uC : ContDiffOn ℝ 2 u Ω)
    (aC : ∀ i j,ContDiffOn ℝ 1 (fun y=>A y i j) Ω)
    (cC : ∀ i,ContDiffOn ℝ 1 (C i) Ω)
    (weak : ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>actualGraphOriginalAffineRow A C u i y) (fun _=>0) φ x)=0) :
    ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      (∫ x,stationaryGraphWeakIntegrand
        (fun y i=>actualGraphOriginalAffineRow A (actualGraphIteratedAffineLower A C u [k])
          (actualGraphAxisDerivative k u) i y) (fun _=>0) φ x)=0 := by
  have F (i : Ix3) : ContDiffOn ℝ 1 (actualGraphOriginalAffineRow A C u i) Ω := by
    have d (j : Ix3) := (aC i j).mul (actualGraph_axis_derivative_local_regular Ω Ω.isOpen j u 1 uC)
    have e : actualGraphOriginalAffineRow A C u i=(fun y=>A y i 0*actualGraphAxisDerivative 0 u y+
        (A y i 1*actualGraphAxisDerivative 1 u y+(A y i 2*actualGraphAxisDerivative 2 u y+C i y))) := by
      funext y
      unfold actualGraphOriginalAffineRow
      rw [Fin.sum_univ_three]
      ring
    rw [e]
    exact (d 0).add ((d 1).add ((d 2).add (cC i)))
  have E := actualGraph_actual_weak_flux_differentiates Ω (actualGraphOriginalAffineRow A C u)
    (fun _=>0) F contDiffOn_const weak (endUnitAxis k)
  have q : chartDirectional (endUnitAxis k) (fun _ : SpaceModel=>(0:ℝ))=fun _=>(0:ℝ) := by
    funext x
    simp [chartDirectional]
  rw [q] at E
  exact actualGraph_weak_zero_of_same_local_flux Ω _ _ (fun i x hx=>
    actualGraph_affine_same_row_derivative A C u x i k (uC.contDiffAt (Ω.isOpen.mem_nhds hx))
      (fun j=>((aC i j).contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero)
      (((cC i).contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero)) E

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_axis_derivative_local_regular
#print axioms EMClassification.Tod4.actualGraph_affine_same_row_derivative
#print axioms EMClassification.Tod4.actualGraph_weak_zero_of_same_local_flux
#print axioms EMClassification.Tod4.actualGraph_original_affine_weak_differentiates
