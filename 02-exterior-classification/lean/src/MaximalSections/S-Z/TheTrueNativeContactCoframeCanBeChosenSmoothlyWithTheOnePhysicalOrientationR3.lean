
import C30RTod5TheOriginalRegisteredHorizontalColumnsGiveTheTrueSmoothContactCoefficientsOnOneRoomR4
import C30RTod5TheActualFutureKillingLapseFixesTheSignOfThePhysicalScreenDensityInItsNativeProductR4
import C30RTod5OneTrueContactFrameUsesThePhysicalOrientationRatherThanTheCoordinateOrderingR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic Tod3.SpinClifford
open Tod3.PairedGeometry
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- An open original contact room has one smooth screen normalization,
and its inverse is smooth as a genuine matrix function. The
orientation correction is constant in this room: the positive
original Killing lapse proves that the uncorrected Cholesky screen
has positive full physical determinant everywhere. One can thus
correct one screen leg by the same physical sign on the whole room,
without picking arbitrary discontinuous pointwise frames. -/
theorem c30rTod5_one_fixed_physical_orientation_corrects_the_smooth_native_contact_coframe_on_the_whole_true_room
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (hs : s∈Ico (0:ℝ) 1) (w : SpaceModel→ℝ)
    {q : H.outside} (W : ActualAffinePhysicalBox H q) (l : SpaceTimeModel→V4)
    (F : SpaceTimeModel→SpaceTimeModel) (orient : W.c30rPositive Q) (good : W.c30rPrimitive Q s l)
    (st : ∀ i,translationInvariantOn (eAxis 0) (fun y=>l y i) W.dom)
    (time : ∀ (y : SpaceTimeModel) (t : ℝ),F (y+t • eAxis 0)=F y+t • eAxis 0)
    (U : Set SpaceModel) (op : IsOpen U) (wd : ContDiffOn ℝ ∞ w U)
    (hE : ∀ y∈U,c30rInsideSource H p (c30rHeightPoint w y) ∧
      c30rOriginalF H (c30rLocalGraphInSpacetime D p w y)<1 ∧
      0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s)
        (c30rHeightSlope w) (c30rHeightPoint w y))
    (fs : ∀ y∈U,ContDiffAt ℝ ∞ F (c30rHeightPoint w y))
    (jac : ∀ y∈U,IsUnit (actualChartJacobian F (c30rHeightPoint w y)).det)
    (phys : ∀ y∈U,∀ᶠ z in 𝓝 (c30rHeightPoint w y),
      F z∈W.dom ∧ c30rOriginalBoxRead W (F z)=c30rSourceRoom D p z)
    (ε : ℝ) (eps : ε=1 ∨ ε= -1) :
    let I := c30rHeightPoint w
    let v := c30rReadOne F l
    let A := c30rSourceRankField D Q p s v
    let n := c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)
    let E := fun y=>c30rNativeHorizontalGraphColumn D Q p s v w (I y)
    let h := c30rTrueInducedHorizontalGram D Q p s w
    let R : (Matrix Ix3 Ix3 ℝ) := Matrix.diagonal (fun i=>if i=0 then ε else 1)
    let C := fun y=>(actualSpinCoframe (h y))⁻¹*R
    let T : SpaceModel→Ix4→SpaceTimeModel := fun y=>Fin.cases (n (I y)) (fun i : Ix3=>∑ j,C y j i • E y j)
    (∀ y∈U,IsUnit (C y).det ∧ (C y).transpose*h y*C y=1 ∧
      (∀ i j,chartB A (I y) (T y i) (T y j)=normDFrame i j) ∧
      0<ε*(normFrameRows (T y)).transpose.det) ∧
    (∀ i j,ContDiffOn ℝ ∞ (fun y=>C y i j) U) ∧
    (∀ i j,ContDiffOn ℝ ∞ (fun y=>(C y)⁻¹ i j) U) := by
  intro I v A n E h R C T
  let C₀ := fun y=>(actualSpinCoframe (h y))⁻¹
  let a := Real.sqrt (1-s^2)
  let N := c30rOriginalMeasuredGraphLapse D Q p s w
  have sc : s∈Icc (0:ℝ) 1 := ⟨hs.1,hs.2.le⟩
  have a0 : 0<a := Real.sqrt_pos.mpr (by
    nlinarith only [mul_pos (sub_pos.mpr hs.2) (show 0<1+s by linarith only [hs.1])])
  have wss (y : SpaceModel) (hy : y∈U) : ContDiffAt ℝ ∞ w y :=
    (wd y hy).contDiffAt (op.mem_nhds hy)
  have state (y : SpaceModel) (hy : y∈U) :=
    c30rPhysicalPositiveHorizontalGramMakesItsOwnFrame D Q p s sc w y
      ((wss y hy).differentiableAt (by simp)) (hE y hy).1 (hE y hy).2.1 (hE y hy).2.2
  have frame (y : SpaceModel) (hy : y∈U) :
      IsUnit (C y).det ∧ (C y).transpose*h y*C y=1 ∧
      (∀ i j,chartB A (I y) (T y i) (T y j)=normDFrame i j) ∧
      0<ε*(normFrameRows (T y)).transpose.det := by
    obtain ⟨hyz,hyf,hyp⟩:=hE y hy
    let z := I y
    let B₀ : Ix3→SpaceTimeModel := fun i=>∑ j,C₀ y j i • E y j
    let T₀ : Ix4→SpaceTimeModel := Fin.cases (n z) B₀
    let J₀ := (normFrameRows T₀).transpose
    let X := (C₀ y)⁻¹ *ᵥ c30rGenuineHorizontalShift D Q p s w y
    have w₂ : ContDiffAt ℝ 2 w y := (wss y hy).of_le (by norm_num)
    obtain ⟨_,cd,_,cg⟩:=state y hy
    have pos : 0<(C₀ y).det := by
      change 0<((actualSpinCoframe (h y))⁻¹).det
      rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
      exact inv_pos.mpr cd
    obtain ⟨norm,_,_⟩:=c30rPhysicalSourceGaugeSuppliesItsOwnJets D Q p s z W l good st F (fs y hy) time (phys y hy)
    have old : ∀ i j,chartB A z (T₀ i) (T₀ j)=normDFrame i j :=
      (c30rPhysicalNativeFourColumnsAreAnOrthonormalFrame D Q p s sc v w y
        (w₂.differentiableAt (by norm_num)) hyz hyf norm.self_of_nhds hyp).2
    have det : IsUnit (C₀ y).det := isUnit_iff_ne_zero.mpr pos.ne'
    obtain ⟨spl,_,np,_,_,_,_,_⟩:=
      c30rTod5_the_actual_oriented_contact_frame_keeps_the_same_native_shape_shift_and_lapse_jet
        D Q p s hs w y w₂ hyz hyf hyp W l F orient good st (fs y hy) time (phys y hy) (C₀ y) det cg
    have raw (i j : Ix3) : E y j i.succ=(1:Matrix Ix3 Ix3 ℝ) i j := by
      let R := c30rTrueLiftVerticalCoefficient D Q p s v w j z
      have equation : E y j=eAxis j.succ+R • eAxis 0 :=
        c30rHorizontalBasisHasTheTrueVerticalCoefficient D Q p s v w z j
      have row := congrArg (fun u : SpaceTimeModel=>u i.succ) equation
      have esc : (eAxis j.succ+R • eAxis 0) i.succ=(1:Matrix Ix3 Ix3 ℝ) i j := by
        change (if i.succ=j.succ then (1:ℝ) else 0)+R*(if i.succ=0 then 1 else 0)=_
        simp only [Fin.succ_inj,Fin.succ_ne_zero,ite_false,mul_zero,add_zero,Matrix.one_apply]
      exact row.trans esc
    have ax (i j : Ix3) : B₀ j i.succ=C₀ y i j := by
      let read := axisRead i.succ
      change read (∑ k : Ix3,C₀ y k j • E y k)=_
      rw [map_sum]
      have item (k : Ix3) : read (C₀ y k j • E y k)=(1 : Matrix Ix3 Ix3 ℝ) i k*C₀ y k j := by
        rw [map_smul]
        change C₀ y k j*E y k i.succ=_
        rw [raw,mul_comm]
      simp_rw [item]
      change ((1 : Matrix Ix3 Ix3 ℝ)*C₀ y) i j=C₀ y i j
      rw [Matrix.one_mul]
    have Jd : N y*J₀.det=a*(C₀ y).det :=
      c30rTod5_real_future_clock_and_lapse_pay_the_signed_native_screen_determinant
        (n z) B₀ (C₀ y) a (N y) X ax spl
    have jp : 0<J₀.det := by
      have price : 0<N y*J₀.det := by rw [Jd]; exact mul_pos a0 pos
      by_contra! bad
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos np.le bad)) price
    have corr : Matrix.diagonal (c30rTod5ScreenCorrection ε J₀)=R := by
      apply congrArg Matrix.diagonal
      funext i
      change (if i=0 then (if 0<ε*J₀.det then 1 else -1) else 1)=(if i=0 then ε else 1)
      rcases eps with p|p
      · simp only [p,one_mul,if_pos jp]
      · have non : ¬0< -J₀.det := by linarith
        simp only [p,neg_one_mul,if_neg non]
    obtain ⟨inv,gram,_,iso,sign,_⟩:=
      c30rTod5_same_normal_and_three_screen_legs_can_be_oriented_by_one_physical_chart_sign
        A z (n z) (E y) (h y) (C₀ y) ε eps det cg old
    dsimp only at inv gram iso sign
    rw [corr] at inv gram iso sign
    exact ⟨inv,gram,iso,sign⟩
  have hh (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>h y i j) U := fun y hy=>
    ((c30rTod5_the_same_native_height_pays_all_smooth_intrinsic_contact_coefficients D Q p s hs w y
      (wss y hy) (hE y hy).1 (hE y hy).2.1 (hE y hy).2.2 W l F orient good st
      (fs y hy) (jac y hy) time (phys y hy)).1 i j).contDiffWithinAt
  have sym (y : SpaceModel) (_ : y∈U) (i j : Ix3) : h y i j=h y j i :=
    congrArg (fun M:(Matrix Ix3 Ix3 ℝ)=>M j i) (c30rTrueHorizontalGramSymmetric D Q p s w y)
  have ch := (actual_native_spin_frames_smooth U h hh sym (fun y hy=>(state y hy).1)).1
  have inv₀ (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>C₀ y i j) U :=
    actualMatrix_inverse_coefficient_contDiffOn U (fun y=>actualSpinCoframe (h y)) ch
      (fun y hy=>(state y hy).2.1.ne') i j
  have cs (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>C y i j) U := by
    simp only [C,Matrix.mul_apply]
    exact ContDiffOn.sum (fun k _=>(inv₀ i k).mul contDiffOn_const)
  refine ⟨frame,cs,?_⟩
  exact actualMatrix_inverse_coefficient_contDiffOn U C cs
    (fun y hy=>isUnit_iff_ne_zero.mp (frame y hy).1)

#print axioms c30rTod5_one_fixed_physical_orientation_corrects_the_smooth_native_contact_coframe_on_the_whole_true_room
end
end EMClassification.Tod4
