import C30RSeatEndsOnTheEntireGenuineMixedFiniteEdgeTheOneOriginalStationaryActionIsAnAllTimeIsometryOfItsOwnSmoothPhysicalAngularMetricR4
import C30RSeatEndsOneActualOrdinaryR20EndOwnsItsFullSourceRecutTheOriginalFiniteConormalAndTheMovingIsometriesOfTheSamePhysicalAngularAreaR3
open Set Filter Function Topology MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- A genuine smooth tensor may be registered using different physical maps on
different open angle patches. Only its tensorial readings are glued. In
particular, this construction never differentiates a global corner cut. -/
private theorem intrinsic_area_atlas_of_the_written_original_form
    {X:Type*}[TopologicalSpace X][ChartedSpace RealAnglePlane X][IsManifold 𝓘(ℝ,RealAnglePlane) ∞ X]
    [MeasurableSpace X][BorelSpace X]
    (γ:X→RealAnglePlane→L[ℝ]RealAnglePlane→L[ℝ]ℝ)
    (g:X→RealAnglePlane→RealAnglePlane→L[ℝ]RealAnglePlane→L[ℝ]ℝ)
    (pos:∀x v,v≠0→0<γ x v v)(sym:∀x v w,γ x v w=γ x w v)
    (F:RealAnglePlane≃L[ℝ]LabelPlane):
    let I:=𝓘(ℝ,RealAnglePlane);let K:=𝓘(ℝ,LabelPlane)
    let c:=fun i:X=>chartAt RealAnglePlane i
    let e:=fun i:X=>(c i).trans F.toHomeomorph.toOpenPartialHomeomorph
    (∀i z,z∈(c i).target→∀u v,g i z u v=
       γ ((c i).symm z) (mfderiv I I (c i).symm z u) (mfderiv I I (c i).symm z v)) →
    (∀i z,z∈(c i).target→∀u v,ContDiffAt ℝ ∞ (fun y=>g i y u v) z) →
    ∃A:ActualOriginalAngleMetricAtlas X,A.chart=e ∧
      (∀i z,A.metric i z=spherePairMatrix (g i (F.symm z)) F.symm.toContinuousLinearMap) ∧
      (∀i z,z∈(A.chart i).target→0<A.realDensity i z) ∧
      ∀P:X≃ₜX,ContMDiff I I ∞ P→
       (∀x (u v:TangentSpace I x),γ (P x) (mfderiv I I P x u) (mfderiv I I P x v)=γ x u v)→A.Isometry P:=by
  intro I K c e back sm
  let B:=fun (i:X)(z:LabelPlane)=>g i (F.symm z)
  let G:=fun i z=>spherePairMatrix (B i z) F.symm.toContinuousLinearMap
  let W:=fun (i:X)(z:LabelPlane)=>mfderiv K I (e i).symm z
  have FS:ContMDiff I K ∞ F:=contMDiff_iff_contDiff.mpr F.contDiff
  have FR:ContMDiff K I ∞ F.symm:=contMDiff_iff_contDiff.mpr F.symm.contDiff
  have ce(i:X):i∈(e i).source:=⟨mem_chart_source _ _,mem_univ _⟩
  have es(i:X)(x:X)(hx:x∈(e i).source):ContMDiffAt I K ∞ (e i) x:=by
    have ss:ContMDiffAt I I ∞ (c i) x:=(contMDiffOn_chart (I:=I) (x:=i)).contMDiffAt ((c i).open_source.mem_nhds hx.1)
    exact FS.contMDiffAt.comp x ss
  have cr(i:X)(z:LabelPlane)(hz:z∈(e i).target):ContMDiffAt I I ∞ (c i).symm (F.symm z):=
    (contMDiffOn_chart_symm (I:=I) (x:=i)).contMDiffAt ((c i).open_target.mem_nhds hz.2)
  have er(i:X)(z:LabelPlane)(hz:z∈(e i).target):ContMDiffAt K I ∞ (e i).symm z:=(cr i z hz).comp z FR.contMDiffAt
  have row(i:X)(z:LabelPlane)(hz:z∈(e i).target)(u v:LabelPlane):
      B i z (F.symm u) (F.symm v)=γ ((e i).symm z) (W i z u) (W i z v):=by
    have wc(w:LabelPlane):W i z w=mfderiv I I (c i).symm (F.symm z) (F.symm w):=by
      have q:=mfderiv_comp_apply (I:=K) (I':=I) (I'':=I) (f:=(F.symm:LabelPlane→RealAnglePlane))
        (g:=((c i).symm:RealAnglePlane→X)) z ((cr i z hz).mdifferentiableAt (by simp))
        (FR.mdifferentiable (by simp) z) w
      rw [mfderiv_eq_fderiv,F.symm.hasFDerivAt.fderiv] at q
      exact q
    rw [wc,wc];exact back i _ hz.2 _ _
  have price(i:X):ContinuousOn (fun z=>Real.sqrt |(G i z).det|) (e i).target:=by
    intro z hz
    have q (j k:Fin 2):ContDiffAt ℝ ∞ (fun y=>G i y j k) z:=
      (sm i (F.symm z) hz.2 (F.symm (labelAxis j)) (F.symm (labelAxis k))).comp z F.symm.contDiff.contDiffAt
    have det:=nullArea_matrix_det_contDiffAt (n:=∞) (G i) (x:=z) q
    exact (Real.continuous_sqrt.continuousAt.comp det.continuousAt.abs).continuousWithinAt
  have trans(P:X→X)(Ps:ContMDiff I I ∞ P)
      (geo:∀x (u v:TangentSpace I x),γ (P x) (mfderiv I I P x u) (mfderiv I I P x v)=γ x u v)
      (i j:X)(z:LabelPlane)(zt:z∈(e i).target)(src:P ((e i).symm z)∈(e j).source):
      let τ:LabelPlane→LabelPlane:=(e j)∘P∘(e i).symm
      DifferentiableAt ℝ τ z ∧ G i z=(sphereTransitionMatrix (fderiv ℝ τ z)).transpose*G j (τ z)*sphereTransitionMatrix (fderiv ℝ τ z):=by
    intro τ
    let x:=(e i).symm z
    have r:=er i z zt
    have a:ContMDiffAt K I ∞ (P∘(e i).symm) z:=Ps.contMDiffAt.comp z r
    have b:ContMDiffAt K K ∞ τ z:=(es j _ src).comp z a
    have tar:τ z∈(e j).target:=(e j).map_source src
    have val:(e j).symm (τ z)=P x:=(e j).left_inv src
    have near:∀ᶠ y in 𝓝 z,P ((e i).symm y)∈(e j).source:=a.continuousAt.preimage_mem_nhds ((e j).open_source.mem_nhds src)
    have eq:((e j).symm:LabelPlane→X)∘τ=ᶠ[𝓝 z]P∘(e i).symm:=near.mono fun y h=>(e j).left_inv h
    have col(w:LabelPlane):W j (τ z) (fderiv ℝ τ z w)=mfderiv I I P x (W i z w):=by
      have c₁:=mfderiv_comp_apply (I:=K) (I':=K) (I'':=I) (g:=((e j).symm:LabelPlane→X)) (f:=τ) z ((er j _ tar).mdifferentiableAt (by simp)) (b.mdifferentiableAt (by simp)) w
      rw [mfderiv_eq_fderiv] at c₁
      have c₂:=mfderiv_comp_apply (I:=K) (I':=I) (I'':=I) (g:=P) (f:=((e i).symm:LabelPlane→X)) z (Ps.mdifferentiable (by simp) x) (r.mdifferentiableAt (by simp)) w
      exact c₁.symm.trans ((DFunLike.congr_fun (eq.mfderiv_eq (I:=K) (I':=I)) w).trans c₂)
    refine ⟨(contMDiffAt_iff_contDiffAt.mp b).differentiableAt (by decide),?_⟩
    change spherePairMatrix _ _=(sphereTransitionMatrix _).transpose*spherePairMatrix (B j (τ z)) F.symm.toContinuousLinearMap*_
    rw [←spherePairMatrix_comp (B j (τ z)) F.symm.toContinuousLinearMap (fderiv ℝ τ z)]
    ext h k
    change B i z (F.symm (labelAxis h)) (F.symm (labelAxis k))=B j (τ z) (F.symm ((fderiv ℝ τ z) (labelAxis h))) (F.symm ((fderiv ℝ τ z) (labelAxis k)))
    rw [row i _ zt,row j _ tar,col,col,val]
    exact (geo x _ _).symm
  let A:ActualOriginalAngleMetricAtlas X:=
    {chart:=e,centered:=ce,metric:=G,densityContinuous:=price,overlap:=fun i j z zt zs=>
      trans id contMDiff_id (fun x u v=>by simp only [mfderiv_id,ContinuousLinearMap.id_apply,id_eq]) i j z zt zs}
  refine ⟨A,rfl,fun _ _=>rfl,?_,fun P Ps iso=>trans P Ps iso⟩
  intro i z hz
  let L:=W i z
  let D:LabelPlane→L[ℝ]LabelPlane→L[ℝ]ℝ:=(ContinuousLinearMap.precomp ℝ L).comp ((γ ((e i).symm z)).comp L)
  have inject:Injective L:=by
    have eq:((e i):X→LabelPlane)∘(e i).symm=ᶠ[𝓝 z]id:=by filter_upwards [(e i).open_target.mem_nhds hz] with y hy;exact (e i).right_inv hy
    have q:=eq.mfderiv_eq (I:=K) (I':=K)
    rw [mfderiv_id] at q
    have left(w:LabelPlane):mfderiv I K (e i) ((e i).symm z) (L w)=w:=by
      have r:=mfderiv_comp_apply (I:=K) (I':=I) (I'':=K) (g:=((e i):X→LabelPlane)) (f:=((e i).symm:LabelPlane→X)) z
        ((es i _ ((e i).map_target hz)).mdifferentiableAt (by simp)) ((er i _ hz).mdifferentiableAt (by simp)) w
      exact r.symm.trans (DFunLike.congr_fun q w)
    intro u v h;exact (left u).symm.trans ((congrArg _ h).trans (left v))
  have symm(u v:LabelPlane):D u v=D v u:=sym _ _ _
  have positive(u:LabelPlane)(nz:u≠0):0<D u u:=pos _ _ (fun h=>nz (inject (h.trans L.map_zero.symm)))
  have b0:labelAxis 0≠0:=by intro h;have a:=congrArg (fun w:LabelPlane=>w 0) h;simp [labelAxis] at a
  have b1(t:ℝ):labelAxis 1-t • labelAxis 0≠0:=by intro h;have a:=congrArg (fun w:LabelPlane=>w 1) h;simp [labelAxis] at a
  have dt:=rayGramDet_positive_of_residual D symm positive b0 b1
  have coeff(h k:Fin 2):A.metric i z h k=D (labelAxis h) (labelAxis k):=row i z hz _ _
  have det:(A.metric i z).det=rayGramDet (D (labelAxis 0) (labelAxis 0)) (D (labelAxis 0) (labelAxis 1)) (D (labelAxis 1) (labelAxis 1)):=by
    rw [Matrix.det_fin_two,coeff,coeff,coeff,coeff,symm (labelAxis 1) (labelAxis 0)];rfl
  change 0<Real.sqrt |(A.metric i z).det|
  rw [det,abs_of_pos dt];exact Real.sqrt_pos.mpr dt

/-- On the actual finite edge of the degree-one section, the angular measure
used by every signed critical recut is the measure of the glued physical
positive two-form metric. No everywhere-smooth map of the cut into spacetime,
no uniform log-height bound, and no prespecified angular period are needed. -/
theorem the_actual_global_mixed_source_of_the_original_degree_section_owns_the_full_same_physical_angular_measure_and_its_signed_recut_law
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(x₀:edgeOf R.sectionSet):
    let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface;let I:=𝓘(ℝ,RealAnglePlane)
    letI :MeasurableSpace E:=borel E; letI :BorelSpace E:=⟨rfl⟩
    ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
      IsOpen U ∧ doubleEdgeOf R⊆U ∧ NativeMixedLabelDynamics R P k U b ∧
      ∃(A:E→NativeMixedMetricRoom H E)(ch:ChartedSpace RealAnglePlane E)(F:RealAnglePlane≃L[ℝ]LabelPlane)
        (B:ActualOriginalAngleMetricAtlas E)(ν:Measure E),
        (∀i,B.chart i=(A i).chart.trans F.toHomeomorph.toOpenPartialHomeomorph) ∧
        (∀i z,B.metric i z=spherePairMatrix (H.actualOrdinarySectionForm (A i).write (F.symm z)) F.symm.toContinuousLinearMap) ∧
        IsFiniteMeasure ν ∧ (∀i,ν.restrict (B.chart i).source=(B.localMeasure i).restrict (B.chart i).source) ∧
        (∀i z,z∈(B.chart i).target→0<B.realDensity i z) ∧
        (∀s,∃φ:E≃ₜE,(∀y,φ y=P s y) ∧ B.Isometry φ ∧ MeasurePreserving φ ν ν) ∧ SamePhysicalReferenceChartCount P B ν:=by
  classical
  intro E X I
  letI :MeasurableSpace E:=borel E
  letI :BorelSpace E:=⟨rfl⟩
  obtain ⟨P,k,U,b,uo,doU,_,dyn,_,_,A,ch,γ,man,pos,sym,ps,iso,real,_,_,_,back,rows⟩:=
    the_original_degree_section_has_a_single_global_smooth_isometric_angular_action_on_its_entire_mixed_edge_with_the_true_signed_labels_and_the_equivariant_material_origin_on_its_genuine_open_region R
  letI :ChartedSpace RealAnglePlane E:=ch
  letI :IsManifold I ∞ E:=man
  letI :CompactSpace E:=isCompact_iff_compactSpace.mp R.mixed.1
  letI :Nonempty E:=⟨x₀⟩
  letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  letI :T2Space E:=inferInstanceAs (T2Space (edgeOf R.sectionSet))
  letI :SecondCountableTopology E:=ChartedSpace.secondCountable_of_sigmaCompact RealAnglePlane (M:=E)
  letI :MetricSpace E:=TopologicalSpace.metrizableSpaceMetric E
  let F:RealAnglePlane≃L[ℝ]LabelPlane:=ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_prod,Module.finrank_self];simp [LabelPlane])
  let G₀ : E → RealAnglePlane → RealAnglePlane →L[ℝ] RealAnglePlane →L[ℝ] ℝ :=
    fun i y => H.actualOrdinarySectionForm (A i).write y
  have raw(i:E)(z:RealAnglePlane)(hz:z∈(chartAt RealAnglePlane i).target)(u v:RealAnglePlane):
      G₀ i z u v=γ ((chartAt RealAnglePlane i).symm z) (mfderiv I I (chartAt RealAnglePlane i).symm z u) (mfderiv I I (chartAt RealAnglePlane i).symm z v):=by
    rw [real i] at hz ⊢;exact (back i z hz u v).symm
  obtain ⟨B,eq,G,pd,move⟩:=intrinsic_area_atlas_of_the_written_original_form γ G₀ pos sym F raw
    (fun i z hz u v=>rows i z (by rwa [←real i]) u v)
  obtain ⟨ν,nf,area⟩:=B.same_actual_label_area_exists
  letI :IsFiniteMeasure ν:=nf
  let φ:ℝ→E≃ₜE:=fun t=>
    {toFun:=P t,invFun:=P (-t),left_inv:=by intro y;rw [←dyn.add,neg_add_cancel,dyn.zero],
     right_inv:=by intro y;rw [←dyn.add,add_neg_cancel,dyn.zero],
     continuous_toFun:=(iso t).1.continuous,continuous_invFun:=(iso (-t)).1.continuous}
  have iso'(t:ℝ):B.Isometry (φ t):=move (φ t) (iso t).1 (iso t).2
  refine ⟨P,k,U,b,uo,doU,dyn,A,ch,F,B,ν,?_,G,nf,area,pd,fun t=>⟨φ t,fun _=>rfl,iso' t,B.same_actual_label_area_measurePreserving ν area (φ t) (iso' t)⟩,?_⟩
  · intro i;rw [eq];change (chartAt RealAnglePlane i).trans _=_;rw [real i]
  · intro a b ab h v hp vp along i T inside smooth f fc K kc kt off
    exact a_single_original_chart_inverse_and_its_actual_angle_shift_on_the_same_radial_interval_have_the_same_physically_normalized_mass H B φ ν area ps.continuous dyn.zero dyn.add iso' a b ab h v hp vp along i (pd i) T inside smooth f fc K kc kt off
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_global_mixed_source_of_the_original_degree_section_owns_the_full_same_physical_angular_measure_and_its_signed_recut_law
