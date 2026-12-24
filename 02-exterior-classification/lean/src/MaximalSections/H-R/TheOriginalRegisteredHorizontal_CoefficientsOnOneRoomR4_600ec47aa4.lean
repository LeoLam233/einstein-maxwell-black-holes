
import C30RTod5TheSameOriginalHeightAndTwoPhysicalFieldsGiveTheActualGapCurrentAndSharpContactRowsR9
import C30RSeatHorizontalNativeSmoothRank
import C30RSeatHorizontalOpenRegister
import integration_tod3.SpinActualNativeFrameConnection

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic Tod3.SpinClifford
open Tod3.PairedGeometry Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- The two original vector legs of the contact bracket are smooth in
the actual physical gauge. In particular their time coefficient
includes both the actual height slope and the recorded primitive. -/
theorem c30rTod5_the_registered_horizontal_height_column_is_smooth_without_flattening_its_clock
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (hs : s∈Icc (0:ℝ) 1)
    (w : SpaceModel→ℝ) (v : SpaceTimeModel→V4) (z : SpaceTimeModel)
    (wd : ContDiffAt ℝ ∞ w (c30rSpatialProjection z))
    (hz : c30rInsideSource H p z) (hf : c30rOriginalF H (c30rSourceRoom D p z)<1)
    (vS : ∀ i,ContDiffAt ℝ ∞ (fun y=>v y i) z) (i : Ix3) :
    ContDiffAt ℝ ∞ (fun y=>c30rNativeHorizontalGraphColumn D Q p s v w y i) z := by
  let f := c30rHeightSlope w
  let L := c30rSourceL D Q p s
  let G := c30rSourceMetric D p
  let U := fun y=>c30rGraphTangentColumn (f y) i
  let V := c30rTrueLiftVerticalCoefficient D Q p s v w i
  have fp : ContDiffAt ℝ ∞ f z :=
    c30rReadSpatialDerivative.contDiff.contDiffAt.comp z
      ((wd.fderiv_right (m:=∞) (by simp)).comp z c30rSpatialProjection.contDiff.contDiffAt)
  have ip : ContDiffAt ℝ ∞ (fun y=>f y i) z := contDiffAt_pi.mp fp i
  have UP : ContDiffAt ℝ ∞ U z := by
    change ContDiffAt ℝ ∞ (fun y=>eAxis i.succ+(f y i) • eAxis 0) z
    exact contDiffAt_const.add (ip.smul contDiffAt_const)
  have LS : ContDiffAt ℝ ∞ L z := (c30rGenuineSharpMetricAndPricesSmooth D Q p s hs z hz hf).2.2
  have GS : ContDiffAt ℝ ∞ G z := (c30rGenuineOriginalSourceDataSmooth D Q p z hz).fst
  have Uj (j : Ix4) : ContDiffAt ℝ ∞ (fun y=>U y j) z :=
    (axisRead j).contDiff.contDiffAt.comp z UP
  have R : ContDiffAt ℝ ∞ (fun y=>chartB G y (eAxis 0) (U y)) z := by
    simp_rw [chartB_eval]
    exact ContDiffAt.sum (fun j _=>ContDiffAt.sum (fun k _=>
      (contDiffAt_pi.mp (contDiffAt_pi.mp GS j) k).mul (contDiffAt_const.mul (Uj k))))
  have P : ContDiffAt ℝ ∞ (fun y=>c30rGaugeOne (v y) (U y)) z := by
    have row (y : SpaceTimeModel) : c30rGaugeOne (v y) (U y)=∑ j,v y j*U y j := by
      simp only [c30rGaugeOne,_root_.sum_apply,_root_.smul_apply,smul_eq_mul] <;> rfl
    simp_rw [row]
    exact ContDiffAt.sum (fun j _=>(vS j).mul (Uj j))
  have VS : ContDiffAt ℝ ∞ V z := by
    change ContDiffAt ℝ ∞ (fun y=>f y i+((-c30rSourceLambda s*L y)*chartB G y (eAxis 0) (U y)-
      c30rGaugeOne (v y) (U y))) z
    exact ip.add (((contDiffAt_const.mul LS).mul R).sub P)
  have e : (fun y=>c30rNativeHorizontalGraphColumn D Q p s v w y i)=
      (fun y=>eAxis i.succ+V y • eAxis 0) :=
    funext (fun y=>c30rHorizontalBasisHasTheTrueVerticalCoefficient D Q p s v w y i)
  rw [e]
  exact contDiffAt_const.add (VS.smul contDiffAt_const)

/-- There is no coefficient regularity premise in the interior
contact argument. On the same actual stationary room, the true h
and N are the metric read on the physical columns and the physical
normal lapse. The original skew Ω is read from the real bracket
with the nonzero physical clock. The true shift is read from the
same normal's spatial legs, hence the physical vector h⁻¹ΩX is
smooth as well. -/
theorem c30rTod5_the_same_native_height_pays_all_smooth_intrinsic_contact_coefficients
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (hs : s∈Ico (0:ℝ) 1)
    (w : SpaceModel→ℝ) (x : SpaceModel) (wd : ContDiffAt ℝ ∞ w x)
    (hz : c30rInsideSource H p (c30rHeightPoint w x))
    (hf : c30rOriginalF H (c30rLocalGraphInSpacetime D p w x)<1)
    (hp : 0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s)
      (c30rHeightSlope w) (c30rHeightPoint w x))
    {q : H.outside} (W : ActualAffinePhysicalBox H q) (l : SpaceTimeModel→V4)
    (F : SpaceTimeModel→SpaceTimeModel) (orient : W.c30rPositive Q) (good : W.c30rPrimitive Q s l)
    (st : ∀ i,translationInvariantOn (eAxis 0) (fun y=>l y i) W.dom)
    (fs : ContDiffAt ℝ ∞ F (c30rHeightPoint w x))
    (jac : IsUnit (actualChartJacobian F (c30rHeightPoint w x)).det)
    (time : ∀ (y : SpaceTimeModel) (t : ℝ),F (y+t • eAxis 0)=F y+t • eAxis 0)
    (phys : ∀ᶠ y in 𝓝 (c30rHeightPoint w x),
      F y∈W.dom ∧ c30rOriginalBoxRead W (F y)=c30rSourceRoom D p y) :
    let h := c30rTrueInducedHorizontalGram D Q p s w
    let N := c30rOriginalMeasuredGraphLapse D Q p s w
    let m := c30rTod5MeasuredContactMass D Q p s w
    let Ω := c30rTrueHorizontalCurvature D Q p s w
    let X := c30rGenuineHorizontalShift D Q p s w
    let Z := fun y=>(h y)⁻¹ *ᵥ (Ω y *ᵥ X y)
    (∀ i j,ContDiffAt ℝ ∞ (fun y=>h y i j) x) ∧
    ContDiffAt ℝ ∞ N x ∧ ContDiffAt ℝ ∞ m x ∧
    (∀ i j,ContDiffAt ℝ ∞ (fun y=>Ω y i j) x) ∧
    (∀ i,ContDiffAt ℝ ∞ (fun y=>X y i) x) ∧
    (∀ i,ContDiffAt ℝ ∞ (fun y=>Z y i) x) := by
  intro h N m Ω X Z
  let I := c30rHeightPoint w
  let z := I x
  let v := c30rReadOne F l
  let G := c30rGSharpFromOriginal D Q p s
  let slope := c30rHeightSlope w
  let A := c30rSourceRankField D Q p s v
  let n := c30rTrueRankedNormal D Q p s v slope
  let a := Real.sqrt (1-s^2)
  let Y := a • eAxis 0
  let E := fun i y=>c30rNativeHorizontalGraphColumn D Q p s v w y i
  have sc : s∈Icc (0:ℝ) 1 := ⟨hs.1,hs.2.le⟩
  have a0 : 0<a := Real.sqrt_pos.mpr (by
    nlinarith only [mul_pos (sub_pos.mpr hs.2) (show 0<1+s by linarith only [hs.1])])
  have wd₂ : ContDiffAt ℝ 2 w x := wd.of_le (by norm_num)
  have wd₁ : DifferentiableAt ℝ w x := wd₂.differentiableAt (by norm_num)
  have IS : ContDiffAt ℝ ∞ I x :=
    actualAxisRepack.symm.contDiff.contDiffAt.comp x (wd.prodMk contDiffAt_id)
  have wz : ContDiffAt ℝ ∞ w (c30rSpatialProjection z) :=
    (show c30rSpatialProjection z=x from c30rHeightPoint_spatial w x).symm ▸ wd
  have dd : DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection z) :=
    (wz.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have gD : DifferentiableAt ℝ G z := (c30rRealParameterFderivFormula D Q p z hz hf s sc).1
  have gJ : MetricJetAt G z := fun i j=>differentiableAt_pi.mp (differentiableAt_pi.mp gD i) j
  have fD : DifferentiableAt ℝ slope z := (c30rPhysicalHeightHessianJet w z dd).1
  have pr := (c30rTrueSharpGraphPressureContinuousAt G slope z gJ fD hp).eventually (Ioi_mem_nhds hp)
  have vs (i : Ix4) : ContDiffAt ℝ ∞ (fun y=>v y i) z :=
    c30rGraphGaugeIsSmoothInTheSameRegister W Q s l good F z fs phys.self_of_nhds.1 i
  obtain ⟨As,ns⟩:=c30rTrueSmoothRankAndNormal D Q p s sc w z wz hz hf hp v vs
  have Es (i : Ix3) : ContDiffAt ℝ ∞ (E i) z :=
    c30rTod5_the_registered_horizontal_height_column_is_smooth_without_flattening_its_clock
      D Q p s sc w v z wz hz hf vs i
  obtain ⟨normal,_,_⟩:=c30rPhysicalSourceGaugeSuppliesItsOwnJets D Q p s z W l good st F fs time phys
  have near : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ 2 w y ∧ c30rInsideSource H p (I y) ∧
      c30rOriginalF H (c30rSourceRoom D p (I y))<1 ∧ 0<stationaryGraphPressure G slope (I y) ∧
      v (I y) 0=1-c30rOriginalActiveD D Q p s (I y) := by
    have room := IS.continuousAt.tendsto.eventually (c30rWholeOriginalChamberNear D Q p z hz hf)
    filter_upwards [wd₂.eventually (by norm_num),room,IS.continuousAt.tendsto.eventually pr,
      IS.continuousAt.tendsto.eventually normal] with y hm ho hr hn
    exact ⟨hm,ho.1,ho.2,hr,hn⟩
  obtain ⟨V,Vo,Vz,VF,_,_,_⟩:=c30rActualRereadingHasOpenSmoothJacobianRoom D p z hz W F fs jac phys
  have zfs : ∀ᶠ u in 𝓝 z,ContDiffAt ℝ ∞ F u := by
    filter_upwards [Vo.mem_nhds Vz] with u hu
    exact (VF u hu).contDiffAt (Vo.mem_nhds hu)
  have p2 : ∀ᶠ u in 𝓝 z,∀ᶠ z' in 𝓝 u,F z'∈W.dom ∧
      c30rOriginalBoxRead W (F z')=c30rSourceRoom D p z' := eventually_eventually_nhds.mpr phys
  have hb (i j : Ix3) : ContDiffAt ℝ ∞ (fun u=>chartB A u (E i u) (E j u)) z := by
    simp_rw [chartB_eval]
    exact ContDiffAt.sum (fun k _=>ContDiffAt.sum (fun l _=>
      (contDiffAt_pi.mp (contDiffAt_pi.mp As k) l).mul
        (((axisRead k).contDiff.contDiffAt.comp z (Es i)).mul
          ((axisRead l).contDiff.contDiffAt.comp z (Es j)))))
  have hh (i j : Ix3) : ContDiffAt ℝ ∞ (fun y=>h y i j) x := by
    have eq : (fun y=>h y i j)=ᶠ[𝓝 x]fun y=>chartB A (I y) (E i (I y)) (E j (I y)) := by
      filter_upwards [near] with y hy
      exact ((c30rMeasuredRankTrueHorizontalFrame D Q p s sc v w y
        (hy.1.differentiableAt (by norm_num))
        hy.2.1 hy.2.2.1 hy.2.2.2.2 hy.2.2.2.1).2.1 i j).symm
    let b : SpaceTimeModel→ℝ := fun u=>chartB A u (E i u) (E j u)
    have pull : ContDiffAt ℝ ∞ (b∘I) x := (hb i j).comp x IS
    exact pull.congr_of_eventuallyEq eq
  let N₄ := fun u=> -chartB A u (n u) Y
  have n₄ : ContDiffAt ℝ ∞ N₄ z := by
    change ContDiffAt ℝ ∞ (fun u=> -chartB A u (n u) Y) z
    apply ContDiffAt.neg
    simp_rw [chartB_eval]
    exact ContDiffAt.sum (fun i _=>ContDiffAt.sum (fun j _=>
      (contDiffAt_pi.mp (contDiffAt_pi.mp As i) j).mul
        (((axisRead i).contDiff.contDiffAt.comp z ns).mul contDiffAt_const)))
  have nEq : N=ᶠ[𝓝 x]N₄∘I := by
    filter_upwards [near] with y path
    exact (c30rMeasuredNativeRankLapse D Q p s sc v slope (I y)
      path.2.1 path.2.2.1 path.2.2.2.2 path.2.2.2.1).symm
  have Ns : ContDiffAt ℝ ∞ N x := (n₄.comp x IS).congr_of_eventuallyEq nEq
  have Ls := (c30rGenuineSharpMetricAndPricesSmooth D Q p s sc z hz hf).2.2.comp x IS
  have L0 : 0<c30rSourceL D Q p s z := c30rTrueGlobalLPositive Q s sc _ hf
  have ms : ContDiffAt ℝ ∞ m x :=
    contDiffAt_const.div (contDiffAt_const.mul Ls) (mul_ne_zero (by norm_num) L0.ne')
  have curvatureSmooth (i j : Ix3) : ContDiffAt ℝ ∞ (fun y=>Ω y i j) x := by
    have br : ContDiffAt ℝ ∞ (chartTrueFieldBracket (E i) (E j)) z :=
      (((Es j).fderiv_right (m:=∞) (by simp)).clm_apply (Es i)).sub
        (((Es i).fderiv_right (m:=∞) (by simp)).clm_apply (Es j))
    have br' : ContDiffAt ℝ ∞ (fun y=>chartTrueFieldBracket (E i) (E j) (I y) 0/a) x := by
      let column : SpaceTimeModel→ℝ := fun u=>chartTrueFieldBracket (E i) (E j) u 0
      have cs : ContDiffAt ℝ ∞ column z := (axisRead 0).contDiff.contDiffAt.comp z br
      have pull : ContDiffAt ℝ ∞ (column∘I) x := cs.comp x IS
      change ContDiffAt ℝ ∞ (fun y=>(column∘I) y/a) x
      exact pull.div contDiffAt_const a0.ne'
    have eq : (fun y=>Ω y i j)=ᶠ[𝓝 x]fun y=>chartTrueFieldBracket (E i) (E j) (I y) 0/a := by
      filter_upwards [near,IS.continuousAt.tendsto.eventually zfs,IS.continuousAt.tendsto.eventually p2]
        with y path fy py
      have data := c30rActualElectrovacBracketIsOriginalThetaCurvature D Q p s hs w y
        path.1 path.2.1 path.2.2.1 W l F orient good st fy time py i j
      have eq := congrArg (fun a : SpaceTimeModel=>a 0) data
      change chartTrueFieldBracket (E i) (E j) (I y) 0=(Ω y i j)*(a*1) at eq
      rw [eq,mul_one,mul_div_cancel_right₀ _ a0.ne']
    exact br'.congr_of_eventuallyEq eq
  have xs (i : Ix3) : ContDiffAt ℝ ∞ (fun y=>X y i) x := by
    have z' : ContDiffAt ℝ ∞ (fun y=> -N y*n (I y) i.succ) x := by
      let column : SpaceTimeModel→ℝ := fun u=>n u i.succ
      have cs : ContDiffAt ℝ ∞ column z := (axisRead i.succ).contDiff.contDiffAt.comp z ns
      have pull : ContDiffAt ℝ ∞ (column∘I) x := cs.comp x IS
      change ContDiffAt ℝ ∞ (fun y=> -N y*(column∘I) y) x
      exact Ns.neg.mul pull
    have eq : (fun y=>X y i)=ᶠ[𝓝 x]fun y=> -N y*n (I y) i.succ := by
      filter_upwards [near] with y path
      have native (j : Ix3) : E j (I y) i.succ=(1:Matrix Ix3 Ix3 ℝ) i j := by
        let R := c30rTrueLiftVerticalCoefficient D Q p s v w j (I y)
        have read : E j (I y)=eAxis j.succ+R • eAxis 0 :=
          c30rHorizontalBasisHasTheTrueVerticalCoefficient D Q p s v w (I y) j
        have e := congrArg (fun u : SpaceTimeModel=>u i.succ) read
        have ex : (eAxis j.succ+R • eAxis 0) i.succ=(1:Matrix Ix3 Ix3 ℝ) i j := by
          change (if i.succ=j.succ then (1:ℝ) else 0)+R*(if i.succ=0 then 1 else 0)=_
          simp only [Fin.succ_inj,Fin.succ_ne_zero,ite_false,mul_zero,add_zero,Matrix.one_apply]
        exact e.trans ex
      have eq := c30rPhysicalGeneratorDecomposesWithTheOriginalHorizontalShift D Q p s sc v w y
        path.2.1 path.2.2.1 path.2.2.2.2 path.2.2.2.1
      let read := axisRead i.succ
      have clock : read (a • eAxis 0)=0 := by
        change a * (if i.succ=0 then (1:ℝ) else 0)=0
        simp only [Fin.succ_ne_zero,ite_false,mul_zero]
      have entry (j : Ix3) : read (E j (I y))=(1 : Matrix Ix3 Ix3 ℝ) i j := native j
      have sumRead : (∑ j : Ix3,read (X y j • E j (I y)))=X y i := by
        have h : (∑ j : Ix3,read (X y j • E j (I y)))=((1 : Matrix Ix3 Ix3 ℝ) *ᵥ X y) i := by
          simp only [Matrix.mulVec,dotProduct,map_smul,entry,smul_eq_mul]
          exact Finset.sum_congr rfl (fun j _=>mul_comm _ _)
        rwa [Matrix.one_mulVec] at h
      have h := congrArg (fun u : SpaceTimeModel=>read u) eq
      change read (a • eAxis 0)=read (N y • n (I y)+∑ j,X y j • E j (I y)) at h
      rw [clock,map_add,map_smul,map_sum,sumRead] at h
      change (0:ℝ)=N y*n (I y) i.succ+X y i at h
      linarith only [h]
    exact z'.congr_of_eventuallyEq eq
  have dH : 0<(h x).det :=
    (c30rTruePhysicalHorizontalVolumeOnActualGraph D Q p s sc w x wd₁ hz hf hp).1
  have hS : ContDiffAt ℝ ∞ h x :=
    contDiffAt_pi.mpr (fun i=>contDiffAt_pi.mpr (hh i))
  have detD : Continuous (fun A:Matrix Ix3 Ix3 ℝ=>A.det) :=
    (contDiffOn_univ.mp (actualMatrix_det_contDiffOn univ id (fun i j=>
      (show ContDiff ℝ ∞ (fun A:Matrix Ix3 Ix3 ℝ=>A i j) from by fun_prop).contDiffOn))).continuous
  let U : Set (Matrix Ix3 Ix3 ℝ) := {X | X.det≠0}
  have openU : IsOpen U := by
    change IsOpen ((fun X : Matrix Ix3 Ix3 ℝ=>X.det) ⁻¹' ({0}:Set ℝ)ᶜ)
    exact isClosed_singleton.isOpen_compl.preimage detD
  have xU : h x∈U := dH.ne'
  have iH (i j : Ix3) : ContDiffAt ℝ ∞ (fun y=>(h y)⁻¹ i j) x := by
    have comp (i j : Ix3) : ContDiffOn ℝ ∞ (fun X : Matrix Ix3 Ix3 ℝ=>X i j) U :=
      (show ContDiff ℝ ∞ (fun X : Matrix Ix3 Ix3 ℝ=>X i j) from by fun_prop).contDiffOn
    have invD : ContDiffAt ℝ ∞ (fun X : Matrix Ix3 Ix3 ℝ=>X⁻¹ i j) (h x) :=
      (actualMatrix_inverse_coefficient_contDiffOn U id comp (fun _ hX=>hX) i j
        (h x) xU).contDiffAt (openU.mem_nhds xU)
    exact invD.comp x hS
  refine ⟨hh,Ns,ms,curvatureSmooth,xs,?_⟩
  intro i
  change ContDiffAt ℝ ∞ (fun y=>((h y)⁻¹ *ᵥ (Ω y *ᵥ X y)) i) x
  simp only [Matrix.mulVec,dotProduct]
  exact ContDiffAt.sum (fun j _=>(iH i j).mul
    (ContDiffAt.sum (fun k _=>(curvatureSmooth j k).mul (xs k))))

#print axioms c30rTod5_the_registered_horizontal_height_column_is_smooth_without_flattening_its_clock
#print axioms c30rTod5_the_same_native_height_pays_all_smooth_intrinsic_contact_coefficients
end
end EMClassification.Tod4
