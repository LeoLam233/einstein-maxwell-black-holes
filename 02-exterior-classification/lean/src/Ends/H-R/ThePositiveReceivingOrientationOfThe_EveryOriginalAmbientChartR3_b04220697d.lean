import C30RSeatEndsTheIntrinsicFourDimensionalOrientationOfTheActualEndImmersionIsConstantBetweenTheOldMovingSectionAndItsReferenceEvenWhenNoOneOriginalChartContainsTheTimeSegmentR3
import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_STATIONARY_PRODUCT_INDUCES_ITS_TRUE_QUOTIENT_ORIENTATION_IN_EVERY_ACTUAL_FROM_AND_TO_CHART_WITHOUT_ASSUMING_ANY_SPATIAL_METRIC_OR_FINAL_MAXIMAL_SECTION_R2

/-! The positive receiving charts in the actual degree-one theorem were
calibrated on the zero slice of its original stationary product.  The zero
of a horizon collar in general has a different time in that product.
No second orientation or second receiving chart is allowed at that event. -/
namespace EMClassification.C30RSeatEnds
open EMClassification Set Filter Function Matrix Tod4 Tod3.RestHarmonic Tod3.ChartCovariance
  Tod3.StationaryRicci Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators Matrix
noncomputable section
variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel Y]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem the_positive_receiving_volume_of_the_same_original_orbit_chart_is_read_at_every_actual_stationary_product_clock_including_the_zero_of_any_distinct_physical_reference
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (s : (ℝ×Y)≃H.actualOutsideOpen)
    (sc : ContMDiff (RModel.prod CutModel) STModel ∞ s)
    (ic : ContMDiff STModel (RModel.prod CutModel) ∞ s.symm)
    (fl : ∀t q,(s (t,q)).val=H.flow.eval t (s (0,q)).val)
    (e : OpenPartialHomeomorph Y SpaceModel)
    (ec : ContMDiffOn CutModel NativeSpaceModel ∞ e e.source)
    (ei : ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target)
    (y : SpaceModel) (hy : y∈e.target) (T : ℝ) (b : M) :
    let ψ := fun t : ℝ => fun x : SpaceModel => (s (t,e.symm x)).val
    ψ T y∈(extChartAt STModel b).source →
    restMassActualNativeSectionPointSign H o (ψ 0) y=1 →
    0<o.sign b (extChartAt STModel b (ψ T y))*(restMassActualNativeSectionAmbientFrame H (ψ T) b y).det := by
  intro ψ hb pos
  let N := H.actualOutsideOpen
  let C := actualAxisRepack
  let j : SpaceTimeModel → M := fun w=>(s ((C w).1,e.symm (C w).2)).val
  let O := (fun w : SpaceTimeModel=>(C w).2) ⁻¹' e.target
  let z := fun t : ℝ => restTimeWrittenSlice t y
  let a := fun t : ℝ => ψ t y
  have part (t : ℝ) (u : SpaceModel) : C (restTimeWrittenSlice t u)=(t,u) := by
    apply Prod.ext
    · exact (rest_time_written_slice_reads t u (0:Ix3)).1
    · apply PiLp.ext; intro i; exact (rest_time_written_slice_reads t u i).2
  have zo (t : ℝ) : z t∈O := by change (C (restTimeWrittenSlice t y)).2∈e.target; rw [part]; exact hy
  have point (t : ℝ) : j (z t)=a t := by
    change (s ((C (restTimeWrittenSlice t y)).1,e.symm (C (restTimeWrittenSlice t y)).2)).val=_
    rw [part]
  have oo : IsOpen O := e.open_target.preimage (continuous_snd.comp C.continuous)
  have jc : ContMDiffOn NativeSpaceTimeModel STModel ∞ j O := by
    have tC : ContMDiffOn STModel RModel ∞ (fun w : SpaceTimeModel=>(C w).1) O :=
      contMDiffOn_iff_contDiffOn.mpr ((contDiff_fst.comp C.contDiff).contDiffOn)
    have yC : ContMDiffOn STModel NativeSpaceModel ∞ (fun w : SpaceTimeModel=>(C w).2) O :=
      contMDiffOn_iff_contDiffOn.mpr ((contDiff_snd.comp C.contDiff).contDiffOn)
    exact (contMDiff_subtype_val (I:=STModel) (U:=N)).comp_contMDiffOn
      (sc.comp_contMDiffOn (tC.prodMk (ei.comp yC (fun _ h=>h))))
  have oD : MapsTo j O H.outside := fun x _ => (s ((C x).1,e.symm (C x).2)).property
  have sr (t : ℝ) : ContMDiffAt NativeSpaceModel STModel ∞ (ψ t) y :=
    (contMDiff_subtype_val (I:=STModel) (U:=N)).contMDiffAt.comp y
      (sc.contMDiffAt.comp y (contMDiffAt_const.prodMk ((ei y hy).contMDiffAt (e.open_target.mem_nhds hy))))
  have rank (t : ℝ) : (restMassActualNativeSectionAmbientFrame H (ψ t) (a t) y).det≠0 := by
    let K : (ℝ×Y)≃(ℝ×Y) := {
      toFun := fun v=>(v.1+t,v.2), invFun := fun v=>(v.1-t,v.2)
      left_inv := fun v=>Prod.ext (add_sub_cancel_right _ _) rfl
      right_inv := fun v=>Prod.ext (sub_add_cancel _ _) rfl }
    let st := K.trans s
    have kc : ContMDiff (RModel.prod CutModel) (RModel.prod CutModel) ∞ K :=
      (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
    have ki : ContMDiff (RModel.prod CutModel) (RModel.prod CutModel) ∞ K.symm :=
      (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
    have ft (u : ℝ) (q : Y) : (st (u,q)).val=H.flow.eval u (st (0,q)).val := by
      change (s (u+t,q)).val=H.flow.eval u (s (0+t,q)).val
      rw [zero_add,fl t q,fl (u+t) q,H.flow.add]
    have r := actualMaterialOrbit_every_genuine_receiving_chart_on_the_original_quotient_has_its_true_full_stationary_frame
      (H:=H) st (sc.comp kc) (ki.comp ic) ft e ec ei y hy
    change (restMassActualNativeSectionAmbientFrame H (fun u=>(s (0+t,e.symm u)).val)
      (s (0+t,e.symm y)).val y).det≠0 at r
    simpa only [zero_add] using r
  have read (t : ℝ) : originalEndImmersionAmbientFrame j (a t) (z t) =
      restMassActualNativeSectionAmbientFrame H (ψ t) (a t) y := by
    let m := a t
    let b := extChartAt STModel m
    let f := b ∘ j
    let k := fun u : SpaceTimeModel => u+t • eAxis 0
    let Ft := f ∘ k
    have translate (u : SpaceModel) (v t' : ℝ) :
        restTimeWrittenSlice v u+t' • eAxis 0=restTimeWrittenSlice (v+t') u := by
      unfold restTimeWrittenSlice
      rw [add_smul]; abel
    have at0 : k (z 0)=z t := by change restTimeWrittenSlice 0 y+_=restTimeWrittenSlice t y; rw [translate,zero_add]
    have bp : j (z t)∈b.source := by rw [point]; exact mem_extChartAt_source _
    have bc : ContMDiffAt STModel NativeSpaceTimeModel ∞ b (j (z t)) :=
      contMDiffAt_extChartAt' (by simpa only [b,extChartAt_source] using bp)
    have fs : DifferentiableAt ℝ f (z t) := (contMDiffAt_iff_contDiffAt.mp (bc.comp _
      ((jc _ (zo t)).contMDiffAt (oo.mem_nhds (zo t))))).differentiableAt (by simp)
    have hf : HasFDerivAt Ft (fderiv ℝ f (z t)) (z 0) := by
      have dk : HasFDerivAt k (ContinuousLinearMap.id ℝ SpaceTimeModel) (z 0) :=
        (hasFDerivAt_id _).add_const _
      have f' : HasFDerivAt f (fderiv ℝ f (z t)) (k (z 0)) := at0.symm ▸ fs.hasFDerivAt
      simpa only [Ft,ContinuousLinearMap.comp_id] using f'.comp (z 0) dk
    have slice : (b ∘ ψ t)=ᶠ[𝓝 y](Ft ∘ restTimeWrittenSlice 0) := by
      apply Eventually.of_forall
      intro u
      change b (ψ t u)=b (j (restTimeWrittenSlice 0 u+t • eAxis 0))
      rw [translate,zero_add]
      change b (ψ t u)=b ((s ((C (restTimeWrittenSlice t u)).1,e.symm (C (restTimeWrittenSlice t u)).2)).val)
      rw [part]
    have action : (fun v : ℝ=>Ft (z 0+v • eAxis 0))=ᶠ[𝓝 0]
        (fun v=>chartWrittenFlow H.flow m (v,Ft (z 0))) := by
      apply Eventually.of_forall
      intro v
      change b (j ((restTimeWrittenSlice 0 y+v • eAxis 0)+t • eAxis 0))=
        b (H.flow.eval v (b.symm (b (j (k (z 0))))))
      rw [translate,zero_add,translate,at0,b.left_inv bp]
      change b (j (z (v+t)))=b (H.flow.eval v (j (z t)))
      rw [point,point]
      change b ((s (v+t,e.symm y)).val)=b (H.flow.eval v ((s (t,e.symm y)).val))
      rw [fl (v+t) _,fl t _,H.flow.add]
    have unit := rest_mass_actual_native_section_frame_is_true_product_Jacobian H (ψ t) m y Ft
      hf.differentiableAt (mem_extChartAt_source _) slice action
    have asMat : actualChartJacobian Ft (z 0)=writtenCoordMatrix (fderiv ℝ f (z t)) := by
      ext i l
      rw [actual_axis_jacobian Ft (z 0) hf.differentiableAt,hf.fderiv]
      rfl
    exact (unit.trans asMat).symm
  have zc : Continuous z := (continuous_id.smul (continuous_const : Continuous (fun _ : ℝ=>eAxis 0))).add continuous_const
  let D := z '' uIcc 0 T
  have incl : D⊆O := by rintro _ ⟨t,_,rfl⟩; exact zo t
  have rk : ∀x∈D,(originalEndImmersionAmbientFrame j (j x) x).det≠0 := by
    rintro _ ⟨t,_,rfl⟩; rw [point,read]; exact rank t
  have eq := every_connected_part_of_the_real_four_dimensional_end_immersion_has_one_original_oriented_frame_sign_including_its_old_graph_and_its_zero_time_reference_at_full_written_rank
    H o j O D oo incl jc oD (isPreconnected_uIcc.image _ zc.continuousOn) rk
    (show z 0∈D from ⟨0,left_mem_uIcc,rfl⟩) (show z T∈D from ⟨T,right_mem_uIcc,rfl⟩)
    (a 0) (a T) (by rw [point]; exact mem_extChartAt_source _) (by rw [point]; exact mem_extChartAt_source _)
  have same (t : ℝ) : originalEndImmersionFrameSign o j (a t) (z t) =
      restMassActualNativeSectionPointSign H o (ψ t) y := by
    unfold originalEndImmersionFrameSign
    rw [point,read]
    rfl
  have ret : restMassActualNativeSectionPointSign H o (ψ T) y=1 :=
    (same T).symm.trans (eq.symm.trans ((same 0).trans pos))
  have ch := rest_mass_actual_native_section_induced_sign_independent H o (ψ T) y (a T) b
    (sr T) (s (T,e.symm y)).property (mem_extChartAt_source _) hb
  change restMassActualNativeSectionPointSign H o (ψ T) y =
    o.sign b (extChartAt STModel b (ψ T y))*restMassActualDetOrientation
      (restMassActualNativeSectionAmbientFrame H (ψ T) b y).det at ch
  let d := (restMassActualNativeSectionAmbientFrame H (ψ T) b y).det
  let ε := o.sign b (extChartAt STModel b (ψ T y))
  have rel : ε*(d/|d|)=1 := ch.symm.trans ret
  have dn : d≠0 := by intro zero; rw [zero,abs_zero,zero_div,mul_zero] at rel; exact zero_ne_one rel
  change 0<ε*d
  have sameD : (ε*d)/|d|=1 := by rwa [mul_div_assoc]
  have calcD := (div_eq_iff (abs_ne_zero.mpr dn)).mp sameD
  rw [calcD,one_mul]
  exact abs_pos.mpr dn
end
end EMClassification.C30RSeatEnds

#print axioms EMClassification.C30RSeatEnds.the_positive_receiving_volume_of_the_same_original_orbit_chart_is_read_at_every_actual_stationary_product_clock_including_the_zero_of_any_distinct_physical_reference
