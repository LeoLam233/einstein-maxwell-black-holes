import integration_tod3.SpinActualNativeCovariantClifford

/-! The true Dirac square in any written h-chart, with the
Levi-Civita Christoffel correction in both covariant Hessian slots.
This is the same smooth spinor used in the Green and weak equations. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNativeSpinTensorHessian (h : SpatialCov2) (z : SpaceModel→Spin)
    (x : SpaceModel) (i j : Ix3) : Spin :=
  actualNativeSpinCov h i (actualNativeSpinCov h j z) x-
    ∑ k : Ix3,actualNativeSpinGamma h i x k j • actualNativeSpinCov h k z x

theorem actual_native_spin_cov_sum
    {I : Type*} (S : Finset I) (h : SpatialCov2) (f : I→SpaceModel→Spin)
    (i : Ix3) (x : SpaceModel)
    (df : ∀ j∈S,∀ a,DifferentiableAt ℝ (fun y=>f j y a) x) :
    actualNativeSpinCov h i (fun y=>∑ j∈S,f j y) x=
      ∑ j∈S,actualNativeSpinCov h i (f j) x := by
  unfold actualNativeSpinCov
  rw [actual_native_spin_partial_finset_sum S f i x df,Finset.sum_add_distrib]
  let A := actualNativeSpinLiftLinear (actualNativeSpinFrameGamma h x i)
  change (∑ j∈S,actualNativeSpinPartial i (f j) x)+A (∑ j∈S,f j x)=
    (∑ j∈S,actualNativeSpinPartial i (f j) x)+∑ j∈S,A (f j x)
  rw [map_sum]

theorem actual_native_Dirac_square_tensor_Hessian
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sym : ∀ y a b,h y a b=h y b a)
    (pos : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (z : SpaceModel→Spin) (hz : ∀ a,ContDiff ℝ ∞ (fun y=>z y a)) (x : SpaceModel) :
    actualNativeCovariantDirac h (actualNativeCovariantDirac h z) x=
      ∑ i : Ix3,∑ j : Ix3,
        clV (actualNativeSpinFrameRow h x i)
          (clV (actualNativeSpinFrameRow h x j) (actualNativeSpinTensorHessian h z x i j)) := by
  let V := fun j y=>actualNativeSpinFrameRow h y j
  let Z := actualNativeSpinCov h
  let Γ := fun i=>actualNativeSpinGamma h i x
  let f := fun j y=>clV (V j y) (Z j z y)
  have F : actualNativeCovariantDirac h z=(fun y=>∑ j : Ix3,f j y) := rfl
  obtain ⟨_,Fr⟩ := actual_native_spin_frames_smooth univ h (fun a b=>(H a b).contDiffOn)
    (fun y _=>sym y) (fun y _=>pos y)
  have vreg (j a : Ix3) : DifferentiableAt ℝ (fun y=>V j y a) x := by
    have Q : ContDiff ℝ ∞ (fun y=>V j y a) := contDiffOn_univ.mp (Fr j a)
    exact Q.differentiable (by simp) x
  have zreg (j : Ix3) (a : Fin 2) := (actual_native_spin_cov_smooth h H sym pos z hz j a).differentiable (by simp) x
  have reg (j : Ix3) := (actual_native_spin_clifford_deriv (V j) (Z j z) x 0 (vreg j) (zreg j)).1
  have A (i j : Ix3) : Z i (f j) x=
      -(∑ k : Ix3,Γ i j k • clV (V k x) (Z j z x))+
        clV (V j x) (Z i (Z j z) x) := by
    have Q := actual_native_spin_cov_Clifford_Leibniz h (V j) (Z j z) x i (vreg j) (zreg j)
    change Z i (f j) x = _ at Q
    rw [Q,actual_native_frame_row_LeviCivita_rule univ isOpen_univ h x (mem_univ x)
      (fun a b=>(H a b).contDiffOn) (fun y _=>sym y) (fun y _=>pos y) i j]
    let L := actualNativeCliffordOnVector (Z j z x)
    change L (-(∑ k : Ix3,Γ i j k • V k x))+_ = -(∑ k : Ix3,Γ i j k • L (V k x))+_
    rw [map_neg,map_sum]
    simp only [map_smul]
    rfl
  have C (i : Ix3) :
      Z i (actualNativeCovariantDirac h z) x=
        ∑ j : Ix3,clV (V j x) (actualNativeSpinTensorHessian h z x i j) := by
    rw [F]
    change actualNativeSpinCov h i (fun y=>∑ j : Ix3,f j y) x=_
    rw [actual_native_spin_cov_sum Finset.univ h f i x (fun j _=>reg j)]
    change (∑ j : Ix3,Z i (f j) x)=_
    simp_rw [A,Finset.sum_add_distrib,Finset.sum_neg_distrib]
    rw [Finset.sum_comm (f:=fun j k : Ix3=>Γ i j k • clV (V k x) (Z j z x))]
    rw [←Finset.sum_neg_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    let L := actualNativeCliffordOnSpin (V j x)
    change -(∑ k : Ix3,Γ i k j • L (Z k z x))+L (Z i (Z j z) x)=
      L (Z i (Z j z) x-∑ k : Ix3,Γ i k j • Z k z x)
    rw [map_sub,map_sum]
    simp only [map_smul]
    abel
  change (∑ i : Ix3,clV (V i x) (Z i (actualNativeCovariantDirac h z) x))=_
  apply Finset.sum_congr rfl
  intro i _
  rw [C]
  exact map_sum (actualNativeCliffordOnSpin (V i x)) _ _

#print axioms actual_native_spin_cov_sum
#print axioms actual_native_Dirac_square_tensor_Hessian
end
end EMClassification.Tod3.SpinClifford
