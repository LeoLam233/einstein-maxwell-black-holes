import integration_tod3.RestActualOriginalPhysicalEndReceipt
import integration_tod3.RestActualNativeSectionRankFromOriginalProduct
import integration_tod3.RestActualNativeSectionKomarBook
import integration_tod3.RestActualPhysicalGraphNativeMetricAtlas

/-! The receiving quotient in the original signed degree argument needs *no*
later spatial metric from a maximal section: its old stationary product
by itself gives the physical four-frame, its source sign, and every
Jacobian transformation law in the canonical smooth charts. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {M S Y:Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel Y]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H:ClassificationInput (M:=M) (S:=S)}
theorem actualMaterialOrbit_every_genuine_receiving_chart_on_the_original_quotient_has_its_true_full_stationary_frame
    (s : ℝ×Y≃H.actualOutsideOpen)
    (sC : ContMDiff (RModel.prod CutModel) STModel ∞ s)
    (iC : ContMDiff STModel (RModel.prod CutModel) ∞ s.symm)
    (flow : ∀ t q,(s (t,q)).val=H.flow.eval t (s (0,q)).val)
    (c:OpenPartialHomeomorph Y SpaceModel)
    (cC:ContMDiffOn CutModel NativeSpaceModel ∞ c c.source)
    (bC:ContMDiffOn NativeSpaceModel CutModel ∞ c.symm c.target)
    (y:SpaceModel)(hy:y∈c.target):
    let Ψ:=fun w:SpaceModel=>(s (0,c.symm w)).val
    (restMassActualNativeSectionAmbientFrame H Ψ (Ψ y) y).det≠0:=by
  classical
  let N:=H.actualOutsideOpen
  let Ψ:=fun w:SpaceModel=>(s (0,c.symm w)).val
  let a := Ψ y
  let e := extChartAt STModel a
  let z := restTimeWrittenSlice 0 y
  let read : SpaceTimeModel→N := fun w=>s ((actualAxisRepack w).1,c.symm (actualAxisRepack w).2)
  let readM : SpaceTimeModel→M := fun w=>(read w).val
  let f := e ∘ readM
  let write : N→SpaceTimeModel := fun p=>actualAxisRepack.symm ((s.symm p).1,c (s.symm p).2)
  let A₀ := (fun w=>(actualAxisRepack w).2) ⁻¹' c.target
  have aOpen : IsOpen A₀ := c.open_target.preimage (continuous_snd.comp actualAxisRepack.continuous)
  have part (w : SpaceModel) : actualAxisRepack (restTimeWrittenSlice 0 w)=(0,w) := by
    apply Prod.ext
    · exact (rest_time_written_slice_reads 0 w (0:Ix3)).1
    · apply PiLp.ext
      intro i
      exact (rest_time_written_slice_reads 0 w i).2
  have zA : z∈A₀ := by change (actualAxisRepack (restTimeWrittenSlice 0 y)).2∈c.target; rw [part]; exact hy
  have zr : readM z=a := by
    change (s ((actualAxisRepack (restTimeWrittenSlice 0 y)).1,c.symm (actualAxisRepack (restTimeWrittenSlice 0 y)).2)).val=a
    rw [part]
  have cc : ContMDiffOn STModel NativeSpaceModel ∞ (fun w=>(actualAxisRepack w).2) A₀ :=
    contMDiffOn_iff_contDiffOn.mpr ((contDiff_snd.comp actualAxisRepack.contDiff).contDiffOn)
  have tc : ContMDiffOn STModel RModel ∞ (fun w=>(actualAxisRepack w).1) A₀ :=
    contMDiffOn_iff_contDiffOn.mpr ((contDiff_fst.comp actualAxisRepack.contDiff).contDiffOn)
  have rC : ContMDiffOn STModel STModel ∞ read A₀ :=
    (sC.contMDiffOn (s:=Set.univ)).comp (tc.prodMk (bC.comp cc (fun _ h=>h))) (fun _ _=>mem_univ _)
  have rMC : ContMDiffOn STModel STModel ∞ readM A₀ :=
    (contMDiff_subtype_val (I:=STModel) (U:=N)).comp_contMDiffOn rC
  let U := A₀∩readM ⁻¹' e.source
  have Uo : IsOpen U := rMC.continuousOn.isOpen_inter_preimage aOpen (isOpen_extChartAt_source a)
  have zU : z∈U := ⟨zA,by change readM z∈e.source; rw [zr]; exact mem_extChartAt_source a⟩
  have eC : ContMDiffOn STModel STModel ∞ e e.source := by
    simpa only [e,extChartAt_source] using
      (contMDiffOn_extChartAt : ContMDiffOn STModel STModel ∞ (extChartAt STModel a) (chartAt SpaceTimeModel a).source)
  have fC : ContDiffOn ℝ ∞ f U := contMDiffOn_iff_contDiffOn.mp
    (eC.comp (rMC.mono inter_subset_left) (fun _ h=>h.2))
  have fD : DifferentiableAt ℝ f z := ((fC z zU).contDiffAt (Uo.mem_nhds zU)).differentiableAt (by simp)
  let O : TopologicalSpace.Opens SpaceTimeModel :=
    ⟨e.target∩e.symm ⁻¹' H.outside,
      (continuousOn_extChartAt_symm a).isOpen_inter_preimage (isOpen_extChartAt_target a) H.actualOutside_isOpen⟩
  let readOld : O→N := fun w=>⟨e.symm w.val,w.property.2⟩
  have readOldC : ContMDiff STModel STModel ∞ readOld := by
    apply (ContMDiff.subtypeVal_comp_iff N _).mp
    change ContMDiff STModel STModel ∞ (fun w : O=>e.symm w.val)
    have W : ContMDiffOn STModel STModel ∞ e.symm e.target := contMDiffOn_extChartAt_symm a
    exact W.comp_contMDiff (contMDiff_subtype_val (I:=STModel) (U:=O)) (fun w=>w.property.1)
  let B := (fun q : N=>(s.symm q).2) ⁻¹' c.source
  have Bo : IsOpen B := c.open_source.preimage (continuous_snd.comp iC.continuous)
  have TC : ContMDiffOn STModel RModel ∞ (fun q : N=>(s.symm q).1) B :=
    (contMDiff_fst.comp iC).contMDiffOn
  have XC : ContMDiffOn STModel NativeSpaceModel ∞ (fun q : N=>c (s.symm q).2) B :=
    cC.comp (contMDiff_snd.comp iC).contMDiffOn (fun _ h=>h)
  let u : ℝ→L[ℝ] SpaceTimeModel := actualAxisRepack.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ ℝ).prod (0:ℝ→L[ℝ] SpaceModel))
  let v : SpaceModel→L[ℝ] SpaceTimeModel := actualAxisRepack.symm.toContinuousLinearMap.comp
    ((0:SpaceModel→L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ SpaceModel))
  have uC : ContMDiff RModel STModel ∞ u := contMDiff_iff_contDiff.mpr u.contDiff
  have vC : ContMDiff NativeSpaceModel STModel ∞ v := contMDiff_iff_contDiff.mpr v.contDiff
  have writeC : ContMDiffOn STModel STModel ∞ write B := by
    have E : write=(fun q=>u (s.symm q).1+v (c (s.symm q).2)) := by
      funext q
      change actualAxisRepack.symm ((s.symm q).1,c (s.symm q).2)=
        actualAxisRepack.symm ((s.symm q).1,0)+actualAxisRepack.symm (0,c (s.symm q).2)
      rw [←map_add]
      congr 1
      exact Prod.ext (add_zero _).symm (zero_add _).symm
    rw [E]
    exact (uC.comp_contMDiffOn TC).add (vC.comp_contMDiffOn XC)
  have graphB (w : SpaceTimeModel) (hw : w∈U) : read w∈B := by
    change (s.symm (s ((actualAxisRepack w).1,c.symm (actualAxisRepack w).2))).2∈c.source
    rw [s.symm_apply_apply]
    exact c.map_target hw.1
  have readO (w : SpaceTimeModel) (hw : w∈U) : f w∈O := by
    refine ⟨e.map_source hw.2,?_⟩
    change e.symm (e (readM w))∈H.outside
    rw [e.left_inv hw.2]
    exact (read w).property
  have oldReadEq (w : SpaceTimeModel) (hw : w∈U) : readOld ⟨f w,readO w hw⟩=read w :=
    Subtype.ext (e.left_inv hw.2)
  let k : SpaceTimeModel→SpaceTimeModel := fun w=>if h : w∈O then write (readOld ⟨w,h⟩) else 0
  have kAgree : (fun w : O=>k w.val)=(fun w : O=>write (readOld w)) :=
    funext (fun w=>dite_eq_left w.property)
  have readB : readOld ⟨f z,readO z zU⟩∈B := by rw [oldReadEq z zU]; exact graphB z zU
  have kSub : ContMDiffAt STModel STModel ∞ (fun w : O=>k w.val) ⟨f z,readO z zU⟩ := by
    rw [kAgree]
    exact ((writeC _ readB).contMDiffAt (Bo.mem_nhds readB)).comp _ readOldC.contMDiffAt
  have kC : ContMDiffAt STModel STModel ∞ k (f z) :=
    (contMDiffAt_subtype_iff (I:=STModel) (I':=STModel) (U:=O) (f:=k)).mp kSub
  have inv : k ∘ f=ᶠ[𝓝 z] id := by
    filter_upwards [Uo.mem_nhds zU] with w hw
    have E : k (f w)=write (readOld ⟨f w,readO w hw⟩) := dite_eq_left (readO w hw)
    change k (f w)=w
    rw [E,oldReadEq w hw]
    change actualAxisRepack.symm ((s.symm (s ((actualAxisRepack w).1,c.symm (actualAxisRepack w).2))).1,
      c (s.symm (s ((actualAxisRepack w).1,c.symm (actualAxisRepack w).2))).2)=w
    rw [s.symm_apply_apply,c.right_inv hw.1,ContinuousLinearEquiv.symm_apply_apply]
  have again : (e ∘ Ψ)=ᶠ[𝓝 y](f ∘ restTimeWrittenSlice 0) := Filter.Eventually.of_forall (fun w=>by
    change e (Ψ w)=e (s ((actualAxisRepack (restTimeWrittenSlice 0 w)).1,
      c.symm (actualAxisRepack (restTimeWrittenSlice 0 w)).2)).val
    rw [part])
  have vFlow : (fun t : ℝ=>f (z+t • eAxis 0))=ᶠ[𝓝 0]
      (fun t=>chartWrittenFlow H.flow a (t,f z)) := Filter.Eventually.of_forall (fun t=>by
    have rel : readM (z+t • eAxis 0)=H.flow.eval t (readM z) := by
      change (s ((actualAxisRepack (z+t • eAxis 0)).1,c.symm (actualAxisRepack (z+t • eAxis 0)).2)).val=_
      rw [actual_axisRepack_translate]
      change (s ((actualAxisRepack z).1+t,c.symm (actualAxisRepack z).2)).val=_
      have E : actualAxisRepack z=(0,y) := part y
      rw [E,zero_add,zr]
      exact flow t (c.symm y)
    change e (readM (z+t • eAxis 0))=e (H.flow.eval t (e.symm (e (readM z))))
    rw [rel,e.left_inv zU.2])
  exact rest_mass_actual_native_section_frame_rank_from_true_local_inverse H Ψ a y f k fD
    ((contMDiffAt_iff_contDiffAt.mp kC).differentiableAt (by simp)) inv
    (mem_extChartAt_source a) again vFlow

theorem actualMaterialOrbit_the_given_four_dimensional_orientation_in_two_genuine_receiving_charts_has_the_exact_spatial_jacobian_sign
    (H:ClassificationInput (M:=M) (S:=S))(o:ActualOrientationOn H.outside)
    (j:Y→M)(jo:∀v,j v∈H.outside)(c d:OpenPartialHomeomorph Y SpaceModel)
    (DC:ContMDiffOn NativeSpaceModel STModel ∞ (j∘d.symm) d.target)
    (x:Y)(hx:x∈c.source∩d.source)
    (tr:DifferentiableAt ℝ (d∘c.symm) (c x))
    (rank:let s:=j∘c.symm
          (restMassActualNativeSectionAmbientFrame H s (s (c x)) (c x)).det≠0):
    let J:=actualSpatialJacobian (d∘c.symm) (c x)
    restMassActualNativeSectionPointSign H o (j∘c.symm) (c x)*J.det=
      restMassActualNativeSectionPointSign H o (j∘d.symm) (d x)*|J.det|:=by
  let y := c x
  let z := d x
  let s := j ∘ c.symm
  let t := j ∘ d.symm
  let a := j x
  let e := extChartAt STModel a
  let f := e ∘ s
  let g := e ∘ t
  let T := (d∘c.symm)
  let L := fderiv ℝ T y
  let J := actualSpatialJacobian T y
  let v := writtenGenerator H.flow a (e a)
  let E := restMassActualNativeSectionAmbientFrame H s a y
  let G := restMassActualNativeSectionAmbientFrame H t a z
  let σ := o.sign a (e a)
  have hy : y∈c.target := c.map_source hx.1
  have hz : z∈d.target := d.map_source hx.2
  have sy : s y=a := congrArg j (c.left_inv hx.1)
  have tz : t z=a := congrArg j (d.left_inv hx.2)
  have tC := (DC z hz).contMDiffAt (d.open_target.mem_nhds hz)
  have zt : t z∈e.source := tz.symm ▸ mem_extChartAt_source a
  have en : ContMDiffOn STModel NativeSpaceTimeModel ∞ e e.source := by
    simpa only [e,extChartAt_source] using
      (contMDiffOn_extChartAt : ContMDiffOn STModel NativeSpaceTimeModel ∞
        (extChartAt STModel a) (chartAt SpaceTimeModel a).source)
  have eC : ContMDiffAt STModel NativeSpaceTimeModel ∞ e a :=
    en.contMDiffAt ((isOpen_extChartAt_source a).mem_nhds (mem_extChartAt_source a))
  have gD : DifferentiableAt ℝ g z := by
    have ee : ContMDiffAt STModel NativeSpaceTimeModel ∞ e (t z) := tz.symm ▸ eC
    exact (contMDiffAt_iff_contDiffAt.mp (ee.comp z tC)).differentiableAt (by simp)
  have R : f=ᶠ[𝓝 y](g ∘ T) := by
    let O := c.target ∩ c.symm ⁻¹' d.source
    have Oopen : IsOpen O := c.symm.continuousOn.isOpen_inter_preimage
      c.open_target d.open_source
    have yy : y∈O := by
      refine ⟨hy,?_⟩
      change c.symm (c x)∈d.source
      rw [c.left_inv hx.1]
      exact hx.2
    filter_upwards [Oopen.mem_nhds yy] with u hu
    change e (j (c.symm u))=
      e (j (d.symm (d (c.symm u))))
    rw [d.left_inv hu.2]
  have Tz : T y=z := congrArg d (c.left_inv hx.1)
  have dg : HasFDerivAt g (fderiv ℝ g z) (T y) := Tz.symm ▸ gD.hasFDerivAt
  have Jf : fderiv ℝ f y=(fderiv ℝ g z).comp L :=
    ((dg.comp y tr.hasFDerivAt).congr_of_eventuallyEq R).fderiv
  have Jv (i : Ix3) : L (endUnitAxis i)=∑ a : Ix3,J a i • endUnitAxis a := by
    change L (endUnitAxis i)=∑ a : Ix3,actualSpatialTransferMatrix L a i • endUnitAxis a
    simp only [actual_spatial_transfer_axis]
    exact (sum_smul_endUnitAxis (L (endUnitAxis i))).symm
  have Ep : E=restMassActualSectionFrame v (fderiv ℝ f y) := by
    unfold E restMassActualNativeSectionAmbientFrame v
    rw [sy]
  have Gq : G=restMassActualSectionFrame v (fderiv ℝ g z) := by
    unfold G restMassActualNativeSectionAmbientFrame v
    rw [tz]
  have I (w : SpaceTimeModel) (i : Ix4) :
      (∑ b : Ix4,(1:Matrix Ix4 Ix4 ℝ) i b*w b)=w i :=
    congrFun (Matrix.one_mulVec (fun j : Ix4=>w j)) i
  have F : (1:Matrix Ix4 Ix4 ℝ)*E=G*restMassActualSpatialBlockExtended J := by
    rw [Ep,Gq]
    apply rest_mass_actual_section_frame_transition 1 J v v (fderiv ℝ f y) (fderiv ℝ g z)
    · intro i
      exact I v i
    · intro i k
      rw [I,Jf,ContinuousLinearMap.comp_apply,Jv]
      let B := (axisRead i).comp (fderiv ℝ g z)
      change B (∑ j : Ix3,J j k • endUnitAxis j)=∑ j : Ix3,B (endUnitAxis j)*J j k
      rw [map_sum]
      exact Finset.sum_congr rfl (fun j _=>by rw [map_smul,smul_eq_mul,mul_comm])
  have j0:J.det≠0:=by
    intro zdet
    have eq:=congrArg Matrix.det F
    rw [one_mul,Matrix.det_mul,rest_mass_actual_spatial_block_extended_det,zdet,mul_zero] at eq
    have er:E.det≠0:=by
      have k:=rank
      change (restMassActualNativeSectionAmbientFrame H s (s y) y).det≠0 at k
      rwa [sy] at k
    exact er eq
  have S : restMassActualNativeSectionPointSign H o s y=σ*restMassActualDetOrientation E.det := by
    unfold restMassActualNativeSectionPointSign E σ
    rw [sy]
  have Q : restMassActualNativeSectionPointSign H o t z=σ*restMassActualDetOrientation G.det := by
    have Eq := rest_mass_actual_native_section_induced_sign_independent H o t z (t z) a tC
      (jo _) (mem_extChartAt_source _) zt
    change restMassActualNativeSectionPointSign H o t z=
      o.sign a (e (t z))*restMassActualDetOrientation G.det at Eq
    rw [tz] at Eq
    exact Eq
  change restMassActualNativeSectionPointSign H o s y*J.det=
    restMassActualNativeSectionPointSign H o t z*|J.det|
  rw [S,Q]
  exact rest_mass_actual_spatial_sign_change_from_same_stationary_column 1 E G J F σ σ
    (by simp) (by simp) j0

theorem ClassificationInput.actualOriginalOrbit_an_arbitrary_pair_of_genuine_receiving_charts_has_the_orientation_of_the_same_original_stationary_product_and_same_spacetime_sign
    (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(D:RestActualOriginalPhysicalEndReceipt H τ):
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let j:=fun v:OrbitSpace H.flow H.outside=>(D.product (0,v)).val
    let σ:=fun c:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel=>restMassActualNativeSectionPointSign H D.orientation (j∘c.symm)
    ∀ c:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel,
    ContMDiffOn CutModel NativeSpaceModel ∞ c c.source→ContMDiffOn NativeSpaceModel CutModel ∞ c.symm c.target→
    (∀y∈c.target,σ c y*σ c y=1 ∧ σ c=ᶠ[𝓝 y] fun _=>σ c y)∧
    ∀d:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel,
      ContMDiffOn CutModel NativeSpaceModel ∞ d d.source→ContMDiffOn NativeSpaceModel CutModel ∞ d.symm d.target→
      ∀x∈c.source∩d.source,σ c (c x)*(actualSpatialJacobian (d∘c.symm) (c x)).det=σ d (d x)* |(actualSpatialJacobian (d∘c.symm) (c x)).det|:=by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  intro j σ c cs ci
  have jc:ContMDiff CutModel STModel ∞ j:=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp
      (D.productSmooth.comp (contMDiff_const.prodMk contMDiff_id))
  let w:=j∘c.symm
  have ws:ContMDiffOn NativeSpaceModel STModel ∞ w c.target:=jc.comp_contMDiffOn ci
  have rank(y:SpaceModel)(hy:y∈c.target):(restMassActualNativeSectionAmbientFrame H w (w y) y).det≠0:=
    actualMaterialOrbit_every_genuine_receiving_chart_on_the_original_quotient_has_its_true_full_stationary_frame
      D.product D.productSmooth D.productInverseSmooth D.flow c cs ci y hy
  have outs(v:OrbitSpace H.flow H.outside):j v∈H.outside:=(D.product (0,v)).property
  constructor
  · intro y hy
    refine ⟨?_,rest_mass_actual_native_section_point_sign_local H D.orientation w c.target c.open_target ws (fun z _=>outs _) y hy (rank y hy)⟩
    let a:=w y
    let e:=extChartAt STModel a
    let b:=D.orientation.sign a (e a)
    let d:=restMassActualDetOrientation (restMassActualNativeSectionAmbientFrame H w a y).det
    have ea:a∈e.source:=mem_extChartAt_source _
    have ed:e.symm (e a)∈H.outside:=by rw [e.left_inv ea];exact outs _
    have b1:b*b=1:=by
      rcases D.orientation.sign_unit a (e a) (e.map_source ea) ed with h|h <;>
        change D.orientation.sign a (e a)*D.orientation.sign a (e a)=1 <;> rw [h] <;> norm_num
    have d1:d*d=1:=rest_mass_actual_det_orientation_squared (rank y hy)
    change (b*d)*(b*d)=1
    calc
      _=(b*b)*(d*d):=by ring
      _=1:=by rw [b1,d1,mul_one]
  · intro d ds di x hx
    exact actualMaterialOrbit_the_given_four_dimensional_orientation_in_two_genuine_receiving_charts_has_the_exact_spatial_jacobian_sign H D.orientation j outs c d (jc.comp_contMDiffOn di) x hx
      ((rest_mass_actual_native_chart_transition_cinfty c d x hx ci ds).differentiableAt (by simp)) (rank _ (c.map_source hx.1))
end
end EMClassification.Tod3.RestHarmonic
#print axioms EMClassification.Tod3.RestHarmonic.ClassificationInput.actualOriginalOrbit_an_arbitrary_pair_of_genuine_receiving_charts_has_the_orientation_of_the_same_original_stationary_product_and_same_spacetime_sign
