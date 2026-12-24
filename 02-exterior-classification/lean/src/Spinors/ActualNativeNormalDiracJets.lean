import integration_tod3.SpinActualNativeGreenSmooth
import integration_tod3.SpinActualNativeNormalSpinFrame
import integration_tod3.SpinLichnerowiczJet

/-! Literal first and second spin jets of the same Dirac test at a
genuine normal chart point of the original h. The actual frame's
first derivative vanishes, rather than suppressing connection
terms by assigning the jets independently. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNativeSpinCov (h : SpatialCov2) (i : Ix3) (z : SpaceModel→Spin) (x : SpaceModel) : Spin :=
  actualNativeSpinPartial i z x+writtenSpinConnection (actualNativeSpinFrameGamma h x i) (z x)

def actualNativeSpinHessianAt (h : SpatialCov2) (z : SpaceModel→Spin) (x : SpaceModel) : SecondSpinJet :=
  fun i j=>actualNativeSpinPartial i (actualNativeSpinCov h j z) x

theorem actual_native_spin_cov_smooth
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sym : ∀ y a b,h y a b=h y b a)
    (pos : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (z : SpaceModel→Spin) (hz : ∀ a,ContDiff ℝ ∞ (fun y=>z y a)) (i : Ix3) (a : Fin 2) :
    ContDiff ℝ ∞ (fun y=>actualNativeSpinCov h i z y a) := by
  have G (j : Fin 3) : ContDiff ℝ ∞ (fun y=>actualNativeSpinFrameGamma h y i j) :=
    contDiffOn_univ.mp (actual_native_spin_coefficient_smooth univ isOpen_univ h
      (fun k l=>(H k l).contDiffOn) (fun y _=>sym y) (fun y _=>pos y) i j)
  let g (j : Fin 3) : SpaceModel→ℂ := fun y=>(actualNativeSpinFrameGamma h y i j/2:ℝ)
  have gg (j : Fin 3) : ContDiff ℝ ∞ (g j) :=
    Complex.ofRealCLM.contDiff.comp ((G j).div_const 2)
  have U (j : Fin 3) (b : Fin 2) : ContDiff ℝ ∞ (fun y=>cl j (z y) b) := by
    fin_cases j <;> fin_cases b
    · exact contDiff_const.mul (hz 1)
    · exact contDiff_const.mul (hz 0)
    · exact hz 1
    · exact (hz 0).neg
    · exact contDiff_const.mul (hz 0)
    · exact contDiff_const.mul (hz 1)
  have V (j k : Fin 3) (b : Fin 2) : ContDiff ℝ ∞ (fun y=>cl j (cl k (z y)) b) := by
    fin_cases j <;> fin_cases b
    · exact contDiff_const.mul (U k 1)
    · exact contDiff_const.mul (U k 0)
    · exact U k 1
    · exact (U k 0).neg
    · exact contDiff_const.mul (U k 0)
    · exact contDiff_const.mul (U k 1)
  exact (((hz a).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).add
    ((((gg 0).mul (V 0 1 a)).add ((gg 1).mul (V 0 2 a))).add ((gg 2).mul (V 1 2 a)))

theorem actual_native_spin_partial_finset_sum {I : Type*} (S : Finset I) (q : I→SpaceModel→Spin)
    (i : Ix3) (x : SpaceModel)
    (H : ∀ j∈S,∀ a,DifferentiableAt ℝ (fun y=>q j y a) x) :
    actualNativeSpinPartial i (fun y=>∑ j∈S,q j y) x=∑ j∈S,actualNativeSpinPartial i (q j) x := by
  funext a
  simp only [actualNativeSpinPartial,Finset.sum_apply]
  rw [fderiv_fun_sum (fun j hj=>H j hj a),sum_apply]

theorem actual_Clifford_on_identity_frame (i : Ix3) (z : Spin) :
    clV (fun j=>(1:SpinRealMatrix) i j) z=cl i z := by
  funext a
  fin_cases i <;> fin_cases a <;> apply Complex.ext <;>
    simp only [Matrix.one_apply] <;> spin_components

theorem actual_native_normal_Dirac_first_read
    (h : SpatialCov2) (x : SpaceModel) (z : SpaceModel→Spin)
    (F1 : actualSpinFrame (h x)=1) (A0 : ∀ i,actualNativeSpinConnection h i x=0) :
    actualNativeCovariantDirac h z x=diracJet (fun i=>actualNativeSpinPartial i z x) := by
  have E (i : Ix3) : actualNativeSpinFrameRow h x i=fun j=>(1:SpinRealMatrix) i j := by
    unfold actualNativeSpinFrameRow
    rw [F1]
  have G (i : Ix3) : actualNativeSpinFrameGamma h x i=0 := by
    unfold actualNativeSpinFrameGamma
    rw [A0]
    funext a
    fin_cases a <;> rfl
  have C : writtenSpinConnection 0 (z x)=0 := by
    simp [writtenSpinConnection]
  simp only [actualNativeCovariantDirac,actualCovariantDiracJet,E,G,C,add_zero,
    actual_Clifford_on_identity_frame,Fin.sum_univ_succ,Fin.sum_univ_zero,diracJet,add_zero]
  abel

theorem actual_native_normal_Dirac_square_read
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sym : ∀ y a b,h y a b=h y b a)
    (pos : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (value : h x=1)
    (normal : ∀ i a b,normCutSpatialPartial (fun y=>h y a b) x i=0)
    (z : SpaceModel→Spin) (hz : ∀ a,ContDiff ℝ ∞ (fun y=>z y a)) :
    actualNativeCovariantDirac h (actualNativeCovariantDirac h z) x=
      diracSquaredAt (actualNativeSpinHessianAt h z x) := by
  have Q (i : Ix3) := actual_native_normal_spin_frame_first_jet univ isOpen_univ h x
    (mem_univ x) (fun a b=>(H a b).contDiffOn) (fun y _=>sym y) (fun y _=>pos y) value normal i
  have F1 := (Q 0).2.1
  have A0 (i : Ix3) := (Q i).2.2.2.2
  have E (i : Ix3) : actualNativeSpinFrameRow h x i=fun j=>(1:SpinRealMatrix) i j := by
    unfold actualNativeSpinFrameRow
    rw [F1]
  have dV (i j : Ix3) :
      actualNativeTangentPartial i (fun y=>actualNativeSpinFrameRow h y j) x=0 := by
    funext a
    exact congrArg (fun M : SpinRealMatrix=>M j a) (Q i).2.2.2.1
  obtain ⟨_,Fr⟩ := actual_native_spin_frames_smooth univ h (fun a b=>(H a b).contDiffOn)
    (fun y _=>sym y) (fun y _=>pos y)
  have vreg (j a : Ix3) : DifferentiableAt ℝ (fun y=>actualNativeSpinFrameRow h y j a) x := by
    have T : ContDiff ℝ ∞ (fun y=>actualNativeSpinFrameRow h y j a) := contDiffOn_univ.mp (Fr j a)
    exact T.differentiable (by simp) x
  have zreg (j : Ix3) (a : Fin 2) := (actual_native_spin_cov_smooth h H sym pos z hz j a).differentiable (by simp) x
  let f (j : Ix3) (y : SpaceModel) : Spin :=
    clV (actualNativeSpinFrameRow h y j) (actualNativeSpinCov h j z y)
  have F (y : SpaceModel) : actualNativeCovariantDirac h z y=∑ j,f j y := by
    unfold actualNativeCovariantDirac actualCovariantDiracJet
    apply Finset.sum_congr rfl
    intro j _
    rfl
  have D (i j : Ix3) := actual_native_spin_clifford_deriv (fun y=>actualNativeSpinFrameRow h y j)
    (actualNativeSpinCov h j z) x i (vreg j) (zreg j)
  have DD (i j : Ix3) : actualNativeSpinPartial i (f j) x=
      cl j (actualNativeSpinHessianAt h z x i j) := by
    have q := (D i j).2
    change actualNativeSpinPartial i (f j) x=_
    rw [q,dV i j,E j,actual_Clifford_on_identity_frame]
    simp [clV,actualNativeSpinHessianAt]
  have S (i : Ix3) :
      actualNativeSpinPartial i (actualNativeCovariantDirac h z) x=
        ∑ j,cl j (actualNativeSpinHessianAt h z x i j) := by
    have M : actualNativeCovariantDirac h z=(fun y=>∑ j,f j y) := funext F
    rw [M,actual_native_spin_partial_finset_sum Finset.univ f i x (fun j _=> (D i j).1)]
    simp only [DD]
  rw [actual_native_normal_Dirac_first_read h x _ F1 A0,diracSquaredAt]
  congr 1
  funext i
  rw [S]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,diracJet,add_zero]
  abel

#print axioms actual_native_normal_Dirac_first_read
#print axioms actual_native_normal_Dirac_square_read
end
end EMClassification.Tod3.SpinClifford
