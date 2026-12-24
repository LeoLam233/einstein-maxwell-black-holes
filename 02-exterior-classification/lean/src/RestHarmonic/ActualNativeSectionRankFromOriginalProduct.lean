import integration_tod3.RestActualNativeSectionFrameRank
import integration_tod3.RestActualNativeSectionFromOriginalProduct

/-! A genuine original stationary product gives the section
transverse frame and its rank. The proof only chooses an ambient
chart around the current physical point; the written spatial
chart may extend arbitrarily far. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel Y]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {A : ActualSpatialMetricAtlas Y}

theorem rest_mass_actual_native_section_rank_from_smooth_original_product
    (s : ℝ×Y≃H.actualOutsideOpen)
    (sC : ContMDiff (RModel.prod CutModel) STModel ∞ s)
    (iC : ContMDiff STModel (RModel.prod CutModel) ∞ s.symm)
    (flow : ∀ t q,(s (t,q)).val=H.flow.eval t (s (0,q)).val)
    (cC : ∀ p,ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart p) (A.chart p).source)
    (bC : ∀ p,ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (p : Y) (y : SpaceModel) (hy : y∈(A.chart p).target) :
    let P := restMassActualNativeSectionFromOriginalProduct s sC bC
    let Ψ := P.lift ∘ (A.chart p).symm
    (restMassActualNativeSectionAmbientFrame H Ψ (Ψ y) y).det≠0 := by
  classical
  let N := H.actualOutsideOpen
  let c := A.chart p
  let P := restMassActualNativeSectionFromOriginalProduct s sC bC
  let Ψ := P.lift ∘ c.symm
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
    rfl
  have cc : ContMDiffOn STModel NativeSpaceModel ∞ (fun w=>(actualAxisRepack w).2) A₀ :=
    contMDiffOn_iff_contDiffOn.mpr ((contDiff_snd.comp actualAxisRepack.contDiff).contDiffOn)
  have tc : ContMDiffOn STModel RModel ∞ (fun w=>(actualAxisRepack w).1) A₀ :=
    contMDiffOn_iff_contDiffOn.mpr ((contDiff_fst.comp actualAxisRepack.contDiff).contDiffOn)
  have rC : ContMDiffOn STModel STModel ∞ read A₀ :=
    (sC.contMDiffOn (s:=Set.univ)).comp (tc.prodMk ((bC p).comp cc (fun _ h=>h))) (fun _ _=>mem_univ _)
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
    (cC p).comp (contMDiff_snd.comp iC).contMDiffOn (fun _ h=>h)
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
    rw [part]
    rfl)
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

#print axioms rest_mass_actual_native_section_rank_from_smooth_original_product
end
end EMClassification.Tod3.RestHarmonic
