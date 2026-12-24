
import C30RTod5TheOriginalMeasuredAccelerationAndTwistWriteTheSameContactCurrentInNativeCoordinatesR3
import C30RSeatHorizontalLapseSpatialJet
import C30RSeatHorizontalFrameShift
import C30RSeatHorizontalTrueTracefree
import C30RSeatHorizontalGaussSkew

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic
open Tod3.PairedGeometry
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

section ActualZeroTwistRead
attribute [local irreducible] chartB c30rSourceRankField c30rTrueRankedNormal
  c30rNativeHorizontalGraphColumn c30rLeviCivitaShape c30rTrueHorizontalCurvature
  c30rOriginalMeasuredGraphLapse chartCovariantVectorSlot

private theorem c30rTod5_the_true_raw_contact_read_only_changes_the_real_scalar_half
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (hs : s∈Ico (0:ℝ) 1)
    (w : SpaceModel→ℝ) (b : SpaceModel) (wd : ContDiffAt ℝ 2 w b)
    (hz : c30rInsideSource H p (c30rHeightPoint w b))
    (hf : c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp : 0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s)
      (c30rHeightSlope w) (c30rHeightPoint w b))
    {q : H.outside} (W : ActualAffinePhysicalBox H q) (l : SpaceTimeModel→V4)
    (F : SpaceTimeModel→SpaceTimeModel) (orient : W.c30rPositive Q) (good : W.c30rPrimitive Q s l)
    (st : ∀ i,translationInvariantOn (eAxis 0) (fun x=>l x i) W.dom)
    (fs : ContDiffAt ℝ ∞ F (c30rHeightPoint w b))
    (time : ∀ (x : SpaceTimeModel) (t : ℝ),F (x+t • eAxis 0)=F x+t • eAxis 0)
    (phys : ∀ᶠ x in 𝓝 (c30rHeightPoint w b),
      F x∈W.dom ∧ c30rOriginalBoxRead W (F x)=c30rSourceRoom D p x)
    (i j : Ix3) :
    let z := c30rHeightPoint w b
    let v := c30rReadOne F l
    let g := c30rSourceRankField D Q p s v
    let n := c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)
    let E := c30rNativeHorizontalGraphColumn D Q p s v w z
    let K := c30rLeviCivitaShape g n z E
    let Ω := c30rTrueHorizontalCurvature D Q p s w b
    let N := c30rOriginalMeasuredGraphLapse D Q p s w b
    chartB g z (chartCovariantVectorSlot g n z (E i)) (E j)=K i j+(N/2)*Ω i j := by
  intro z v g n E K Ω N
  have h : chartB g z (chartCovariantVectorSlot g n z (E i)) (E j)=K i j+N*Ω i j/2 :=
    c30rMeasuredNormalDerivativePaysItsActualThetaBracket D Q p s hs w b wd hz hf hp
      W l F orient good st fs time phys i j
  have re : N*Ω i j/2=(N/2)*Ω i j := mul_div_right_comm _ _ _
  exact h.trans (congrArg (fun q : ℝ=>K i j+q) re)

end ActualZeroTwistRead

-- Reduction is not needed to identify these original geometric maps:
-- the measured shape and its read in the frame use the same arguments.
attribute [local irreducible] chartB c30rSourceRankField c30rTrueRankedNormal
  c30rNativeHorizontalGraphColumn c30rTrueHorizontalCurvature c30rOriginalMeasuredGraphLapse

set_option diagnostics true in
set_option maxRecDepth 2048 in
/-- Change only the three actual horizontal vectors into a normalized
basis, allowing its physical orientation correction. The trace,
shift and skew normal derivative all remain those of the same
registered height; the lapse is its measured original scalar. -/
theorem c30rTod5_the_actual_oriented_contact_frame_keeps_the_same_native_shape_shift_and_lapse_jet
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (hs : s∈Ico (0:ℝ) 1)
    (w : SpaceModel→ℝ) (b : SpaceModel) (wd : ContDiffAt ℝ 2 w b)
    (hz : c30rInsideSource H p (c30rHeightPoint w b))
    (hf : c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp : 0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s)
      (c30rHeightSlope w) (c30rHeightPoint w b))
    {q : H.outside} (W : ActualAffinePhysicalBox H q) (l : SpaceTimeModel→V4)
    (F : SpaceTimeModel→SpaceTimeModel) (orient : W.c30rPositive Q) (good : W.c30rPrimitive Q s l)
    (st : ∀ i,translationInvariantOn (eAxis 0) (fun x=>l x i) W.dom)
    (fs : ContDiffAt ℝ ∞ F (c30rHeightPoint w b))
    (time : ∀ (x : SpaceTimeModel) (t : ℝ),F (x+t • eAxis 0)=F x+t • eAxis 0)
    (phys : ∀ᶠ x in 𝓝 (c30rHeightPoint w b),
      F x∈W.dom ∧ c30rOriginalBoxRead W (F x)=c30rSourceRoom D p x)
    (C : Matrix Ix3 Ix3 ℝ) (c0 : IsUnit C.det)
    (gram : C.transpose*c30rTrueInducedHorizontalGram D Q p s w b*C=1) :
    let z := c30rHeightPoint w b
    let v := c30rReadOne F l
    let g := c30rSourceRankField D Q p s v
    let n := c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)
    let E := c30rNativeHorizontalGraphColumn D Q p s v w z
    let e := fun i : Ix3=>∑ j,C j i • E j
    let Y := Real.sqrt (1-s^2) • eAxis 0
    let N := c30rOriginalMeasuredGraphLapse D Q p s w
    let N₄ := fun y=> -chartB g y (n y) Y
    let X := C⁻¹ *ᵥ c30rGenuineHorizontalShift D Q p s w b
    let k := C.transpose*c30rLeviCivitaShape g n z E*C
    let O := C.transpose*c30rTrueHorizontalCurvature D Q p s w b*C
    let c := c30rAxialTrueTwist O
    (Y=N b • n z+∑ i,X i • e i) ∧ N₄ z=N b ∧ 0<N b ∧
    (∀ i,fderiv ℝ N₄ z (E i)=fderiv ℝ N b (endUnitAxis i)) ∧
    k.transpose=k ∧ (k.trace=0 ↔ c30rTrueSharpGraphEquation (c30rGSharpFromOriginal D Q p s) w b) ∧
    O=horizontalCurvatureMatrix c ∧
    ∀ i j,chartB g z (chartCovariantVectorSlot g n z (e i)) (e j)=
      k i j+(N b/2)*horizontalCurvatureMatrix c i j := by
  intro z v g n E e Y N N₄ X k O c
  let a := Real.sqrt (1-s^2)
  let h := c30rTrueInducedHorizontalGram D Q p s w b
  let K := c30rLeviCivitaShape g n z E
  let Ω := c30rTrueHorizontalCurvature D Q p s w b
  let X₀ := c30rGenuineHorizontalShift D Q p s w b
  let B : SpaceTimeModel→L[ℝ]SpaceTimeModel := chartCovariantVectorSlot g n z
  have sc : s∈Icc (0:ℝ) 1 := ⟨hs.1,hs.2.le⟩
  obtain ⟨norm,vd,vt⟩:=c30rPhysicalSourceGaugeSuppliesItsOwnJets D Q p s z W l good st F fs time phys
  let L : ℝ := c30rSourceL D Q p s z
  let P : ℝ := stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) z
  have Nsame : N b=c30rScaledPhysicalLapse s L P := by
    unfold N c30rOriginalMeasuredGraphLapse
    rfl
  have read : N₄ z=N b := by
    rw [Nsame]
    exact c30rMeasuredNativeRankLapse D Q p s sc v (c30rHeightSlope w) z hz hf norm.self_of_nhds hp
  have lp : 0<L := c30rTrueGlobalLPositive Q s sc _ hf
  have a0 : 0<a := Real.sqrt_pos.mpr (by
    nlinarith only [mul_pos (sub_pos.mpr hs.2) (show 0<1+s by linarith only [hs.1])])
  have Pp : 0<P := hp
  have np : 0<N b := by
    rw [Nsame, c30rScaledPhysicalLapse]
    exact div_pos (mul_pos a0 (Real.rpow_pos_of_pos lp (1/3:ℝ))) (mul_pos lp (Real.sqrt_pos.mpr Pp))
  have dx : C *ᵥ X=X₀ := by
    change C *ᵥ (C⁻¹ *ᵥ X₀)=X₀
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv C c0,Matrix.one_mulVec]
  have decomp : Y=N b • n z+∑ i,X i • e i := by
    have eq := c30rPhysicalGeneratorDecomposesWithTheOriginalHorizontalShift D Q p s sc v w b
      hz hf norm.self_of_nhds hp
    change Y=N b • n z+∑ j,X₀ j • E j at eq
    rw [eq]
    congr 1
    simp only [e,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [←Finset.sum_smul]
    have jx:=congrFun dx j
    change (∑ i,C j i*X i)=X₀ j at jx
    have jx' : (∑ i,X i*C j i)=X₀ j := by simpa only [mul_comm] using jx
    rw [jx']
  have ks : K.transpose=K := by
    ext i j
    change (2:ℝ)⁻¹*(chartB g z (E j) (B (E i))+chartB g z (E i) (B (E j)))=
      (2:ℝ)⁻¹*(chartB g z (E i) (B (E j))+chartB g z (E j) (B (E i)))
    ring
  have sym : k.transpose=k := by
    change (C.transpose*K*C).transpose=C.transpose*K*C
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,ks,Matrix.mul_assoc]
  have hi : h⁻¹=C*C.transpose :=
    c30rTod5_true_normalized_frame_reads_the_same_inverse_Gram h C c0 gram
  have tr : k.trace=(h⁻¹*K).trace := by
    change ((C.transpose*K)*C).trace=_
    rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,←hi]
  have tf : k.trace=0 ↔ c30rTrueSharpGraphEquation (c30rGSharpFromOriginal D Q p s) w b := by
    rw [tr]
    exact (c30rActualSharpDivergenceIsTrueHorizontalCurvature D Q p s sc w b wd hz hf hp
      v norm vd vt).2.symm
  have oa : Ω.transpose= -Ω := by
    ext i j
    exact c30rTrueHorizontalCurvatureSkew D Q p s w b j i
  have os : O.transpose= -O := by
    change (C.transpose*Ω*C).transpose= -(C.transpose*Ω*C)
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,oa,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  have oc : O=horizontalCurvatureMatrix c := c30rSkewIsItsTrueAxialMatrix O os
  have raw (i j : Ix3) : chartB g z (B (E i)) (E j)=K i j+(N b/2)*Ω i j :=
    c30rTod5_the_true_raw_contact_read_only_changes_the_real_scalar_half D Q p s hs w b wd hz hf hp
      W l F orient good st fs time phys i j
  refine ⟨decomp,read,np,?_,sym,tf,oc,?_⟩
  · intro i
    exact c30rMeasuredLapseJetOnEachActualHorizontalColumn D Q p s hs w b wd hz hf hp v norm vd vt i
  · intro i j
    let R := K+(N b/2) • Ω
    have entry (u v : Ix3) : chartB g z (B (E u)) (E v)=R u v := raw u v
    calc
      _=(C.transpose*R*C) i j := by
        have first (x : SpaceTimeModel) :
            chartB g z (B (e i)) x=∑ u : Ix3,C u i*chartB g z (B (E u)) x := by
          simp only [e,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
        have second (u : Ix3) :
            chartB g z (B (E u)) (e j)=∑ v : Ix3,C v j*R u v := by
          simp only [e,map_sum,map_smul,smul_eq_mul,entry]
        rw [first,Matrix.mul_assoc,Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro u _
        simp only [second,Matrix.transpose_apply,Matrix.mul_apply]
        congr 1
        apply Finset.sum_congr rfl
        intro v _
        exact mul_comm _ _
      _=k i j+(N b/2)*O i j := by
        change (C.transpose*(K+(N b/2) • Ω)*C) i j=_
        simp only [Matrix.mul_add,Matrix.add_mul,mul_smul_comm,smul_mul_assoc,
          Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,k,O,K,Ω]
      _=_ := by rw [oc]

#print axioms c30rTod5_the_actual_oriented_contact_frame_keeps_the_same_native_shape_shift_and_lapse_jet
end
end EMClassification.Tod4
