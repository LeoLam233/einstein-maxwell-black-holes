import C30RTod5TheActualWrittenMaximalRoofHasZeroGaugeForAnyNormalToTheSameThreeSpatialColumns
import C30RTod5TheMeasuredInteriorAngleOfTheSameActualFiniteGraphSuppliesItsBoundedJetAndStrictPressureInTheTrueRegularSignedRoom

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic Tod3.Recovery
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

private theorem oldMaximalGaugeSameGraphGerm
    (A:Cov2){f g m:V→E}{x:V}(eq:f=ᶠ[𝓝 x] g):
    actualGraphImmersionMaximalGauge A f m x=actualGraphImmersionMaximalGauge A g m x:=by
  have C:=eq.eq_of_nhds
  have D:fderiv ℝ f x=fderiv ℝ g x:=eq.fderiv_eq
  have near:fderiv ℝ f=ᶠ[𝓝 x]fderiv ℝ g:=eq.fderiv
  have DD:fderiv ℝ (fderiv ℝ f) x=fderiv ℝ (fderiv ℝ g) x:=near.fderiv_eq
  have h:actualGraphImmersionNativeH A f x=actualGraphImmersionNativeH A g x:=by
    ext i l;unfold actualGraphImmersionNativeH immersionMetric;rw [C,D]
  have k:actualGraphImmersionNativeK A f m x=actualGraphImmersionNativeK A g m x:=by
    have a:immersionSecond A f x=immersionSecond A g x:=by unfold immersionSecond;rw [C,D,DD]
    ext i l;unfold actualGraphImmersionNativeK actualGraphImmersionNativeKField;rw [C,a]
  unfold actualGraphImmersionMaximalGauge
  rw [h,k]

/-- An exact reverse spacetime reader into the adapted original roof is
enough. The replacement graph is not independently solved, the clock
may mix with orbit coordinates, and its own full-rank orbit recut is
deduced from the actual regular immersion. -/
theorem c30rTod5_the_same_physical_tilted_old_section_owns_its_unaltered_geometric_maximality_and_genuine_future_unit_normal
    (G A:Cov2)(F:E→E)(R:V→V)(h:V→ℝ)(n₀:V→E)(x:V)
    (W O:Set E)(Wo:IsOpen W)(Oo:IsOpen O)
    (Gs:∀i k,ContDiffOn ℝ ∞ (fun z=>G z i k) W)
    (As:∀i k,ContDiffOn ℝ ∞ (fun z=>A z i k) O)
    (Gd:∀z∈W,(G z).det≠0)(Ad:∀z∈O,(A z).det≠0)
    (Gy:∀z∈W,(G z).transpose=G z)(Ay:∀z∈O,(A z).transpose=A z)
    (hs:ContDiffAt ℝ ∞ h x)(rs:ContDiffAt ℝ 2 R x):
    let j:=actualGraphTiltedRepackImmersion h
    let j₀:=restTimeWrittenSlice (0:ℝ)
    let z:=j x
    let y:=R x
    let p:=actualGraphVerticalPhysicalSlope h
    let v:=stationaryGraphNormalCoord G p z
    z∈W → j₀ y∈O → WrittenIsometryAt G A F z →
    (F∘j)=ᶠ[𝓝 x](j₀∘R) →
    (∀u:E,chartB G z u u<0→∀w:E,chartB G z u w=0→w≠0→0<chartB G z w w) →
    chartB G z (eAxis 0) (eAxis 0)<0 →
    chartB A (j₀ y) (n₀ y) (n₀ y)= -1 →
    (∀w,chartB A (j₀ y) (n₀ y) (fderiv ℝ j₀ y w)=0) →
    chartB A (j₀ y) (n₀ y) (eAxis 0)≠0 →
    (actualGraphImmersionNativeH A j₀ y).det≠0 →
    actualGraphImmersionMaximalGauge A j₀ n₀ y=0 →
    0<stationaryGraphPressure G p z ∧ chartB G z v v= -1 ∧
      (∀w,chartB G z v (fderiv ℝ j x w)=0) ∧ chartB G z v (eAxis 0)<0 ∧
      actualGraphImmersionMaximalGauge G j (fun w=>stationaryGraphNormalCoord G p (j w)) x=0:=by
  intro j j₀ z y p v Z Y iso same lor tim Aunit Aort Atime Agram Azero
  let L:=fderiv ℝ F z
  have jS:ContDiffAt ℝ ∞ j x:=actualAxisRepack.symm.contDiff.contDiffAt.comp x
    (hs.prodMk contDiffAt_id)
  have jD:DifferentiableAt ℝ j x:=jS.differentiableAt (by simp)
  have j₀S:ContDiff ℝ ∞ j₀:=contDiff_const.add restSpatialToSpaceTime.contDiff
  have value:F z=j₀ y:=same.eq_of_nhds
  have tgt:F z∈O:=value.symm ▸ Y
  obtain ⟨gJet,_,gConn⟩:=c30rTod5_the_real_written_LeviCivita_and_spray_need_only_the_native_open_symmetric_metric
    G W Wo Gs Gd Gy
  obtain ⟨aJet,_,aConn⟩:=c30rTod5_the_real_written_LeviCivita_and_spray_need_only_the_native_open_symmetric_metric
    A O Oo As Ad Ay
  have gNe:IsUnit (G z).det:=isUnit_iff_ne_zero.mpr (Gd z Z)
  have Li:Injective L:=by
    intro u w heq
    apply rest_mass_actual_written_metric_right_slot_nondegenerate G z u w gNe
    intro b
    calc
      _=chartB A (F z) (L b) (L u):=(iso.pair b u).symm
      _=chartB A (F z) (L b) (L w):=congrArg (chartB A (F z) (L b)) heq
      _=_:=iso.pair b w
  have Lo:Surjective L:=(LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mp Li
  have conn:=writtenIsometry_connection_map iso (gConn z Z) (aConn _ tgt) (gJet z Z).1 (Gd z Z)
    (aJet _ tgt).1 (Ad _ tgt) (aConn _ tgt).symm Lo
    (fun u w b=>rest_mass_actual_written_metric_right_slot_nondegenerate A (F z) u w
      (isUnit_iff_ne_zero.mpr (Ad _ tgt)) b)
  have jDformula(w:V):fderiv ℝ j x w=actualAxisRepack.symm (fderiv ℝ h x w,w):=
    actualGraph_same_tilted_repack_immersion_true_differential h x w (hs.differentiableAt (by simp))
  have ji:Injective (fderiv ℝ j x):=by
    intro u w err
    rw [jDformula,jDformula] at err
    exact congrArg Prod.snd (actualAxisRepack.symm.injective err)
  have Rdiff:DifferentiableAt ℝ R x:=rs.differentiableAt (by norm_num)
  have chains(w:V):L (fderiv ℝ j x w)=fderiv ℝ j₀ y (fderiv ℝ R x w):=by
    have eq:fderiv ℝ (F∘j) x=fderiv ℝ (j₀∘R) x:=same.fderiv_eq
    rw [fderiv_comp x (iso.smooth.differentiableAt (by norm_num)) jD,
      fderiv_comp x (j₀S.differentiable (by simp) y) Rdiff] at eq
    exact congrArg (fun M:V→L[ℝ]E=>M w) eq
  have Ri:Injective (fderiv ℝ R x):=by
    intro u w err
    apply ji
    apply Li
    rw [chains,chains,err]
  let K:V≃ₗ[ℝ]V:=LinearEquiv.ofBijective (fderiv ℝ R x).toLinearMap
    ⟨Ri,(LinearMap.injective_iff_surjective (f:=(fderiv ℝ R x).toLinearMap)).mp Ri⟩
  have Rd:(actualSpatialJacobian R x).det≠0:=by
    rw [actualSpatialJacobian,actual_spatial_transfer_det]
    exact K.isUnit_det'.ne_zero
  obtain ⟨u,Lu⟩:=Lo (n₀ y)
  have un:chartB G z u u= -1:=by rw [←iso.pair,show (fderiv ℝ F z) u=n₀ y from Lu,value];exact Aunit
  have ort(w:V):chartB G z u (fderiv ℝ j x w)=0:=by
    rw [←iso.pair,show (fderiv ℝ F z) u=n₀ y from Lu,value,show (fderiv ℝ F z) (fderiv ℝ j x w)=_
      from chains w]
    exact Aort _
  have nn:chartB G z u (eAxis 0)≠0:=by
    intro e
    have z0:(eAxis 0:E)≠0:=by
      intro eZero
      rw [eZero,map_zero] at tim
      exact lt_irrefl _ tim
    exact (lor u (by rw [un];norm_num) (eAxis 0) e z0).not_gt tim
  obtain ⟨c,c2,fut⟩:∃c:ℝ,c*c=1 ∧ chartB G z (c • u) (eAxis 0)<0:=by
    by_cases n:chartB G z u (eAxis 0)<0
    · exact ⟨1,by norm_num,by simpa only [one_smul] using n⟩
    · refine ⟨-1,by norm_num,?_⟩
      simpa only [neg_smul,one_smul,map_neg,ContinuousLinearMap.neg_apply,neg_lt_zero] using lt_of_le_of_ne
        (le_of_not_gt n) (Ne.symm nn)
  have un':chartB G z (c • u) (c • u)= -1:=by
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,un]
    calc c*(c*(-1))=(c*c)*(-1):=(mul_assoc _ _ _).symm
         _= -1:=by rw [c2,one_mul]
  have ort'(w:V):chartB G z (c • u) (fderiv ℝ j x w)=0:=by
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,ort,mul_zero]
  obtain ⟨pressure,normal,_⟩:=c30rTod5_the_true_unit_normal_on_the_actual_regraph_determines_its_regular_pressure_and_normal_literally
    G h x (hs.differentiableAt (by simp)) (c • u) (Gy z Z) gNe un' ort' (neg_pos.mpr fut)
  have nv:v=c • u:=normal
  have pg:0<stationaryGraphPressure G p z:=by
    rw [pressure]
    exact sq_pos_of_pos (inv_pos.mpr (neg_pos.mpr fut))
  let n:=fun w=>stationaryGraphNormalCoord G p (j w)
  let m:=fun w=>fderiv ℝ F (j w) (n w)
  have mv:m x=c • n₀ y:=by
    change L v=_
    rw [nv,map_smul,Lu]
  have mOrt(w:V):chartB A (j₀ y) (m x) (fderiv ℝ j₀ y w)=0:=by
    simp only [mv,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,Aort,mul_zero]
  have gauge:=c30rTod5_the_same_original_roof_keeps_zero_maximal_trace_for_its_own_normal_line_in_each_actual_spatial_recut
    A R n₀ m x (aConn _ Y) (isUnit_iff_ne_zero.mpr (Ad _ Y)) rs Rd Agram Aort Atime mOrt Azero
  have near:∀ᶠ w in 𝓝 x,DifferentiableAt ℝ j w ∧ DifferentiableAt ℝ F (j w):=
    (((jS.of_le (by simp):ContDiffAt ℝ 1 j x).eventually (by norm_num)).and
      (jD.continuousAt.tendsto.eventually (iso.smooth.eventually (by norm_num)))).mono
      (fun w ⟨a,b⟩=>⟨a.differentiableAt (by norm_num),b.differentiableAt (by norm_num)⟩)
  have keep:=kn_actual_the_actual_ambient_isometry_and_its_original_connection_transport_keep_the_same_induced_maximal_gauge_with_its_pushed_true_normal
    G A j n F x (jS.of_le (by simp)) near iso conn
  refine ⟨pg,nv.symm ▸ un',fun w=>nv.symm ▸ ort' w,nv.symm ▸ fut,?_⟩
  change actualGraphImmersionMaximalGauge G j n x=0
  exact keep.symm.trans ((oldMaximalGaugeSameGraphGerm A (m:=m) same).trans gauge)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_physical_tilted_old_section_owns_its_unaltered_geometric_maximality_and_genuine_future_unit_normal
