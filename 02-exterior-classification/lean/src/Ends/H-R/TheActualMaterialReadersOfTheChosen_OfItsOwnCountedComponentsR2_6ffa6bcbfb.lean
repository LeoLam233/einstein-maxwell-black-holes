import C30RSeatEndsTheGenuineMixedAngularIsometryAtlasRecognizesTheSameMaterialCutAndTheSameRegisteredOriginAcrossIndependentPhaseChoicesInItsOwnCoordinates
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
theorem a_positive_intrinsic_original_angle_metric_in_the_given_written_smooth_atlas_produces_the_corresponding_positive_area_charts_smooth_in_that_same_structure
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
      (∀i,ContMDiffOn I K ∞ (A.chart i) (A.chart i).source) ∧
      (∀i,ContMDiffOn K I ∞ (A.chart i).symm (A.chart i).target) ∧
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
  refine ⟨A,rfl,fun _ _=>rfl,?_,fun i x hx=>(es i x hx).contMDiffWithinAt,
    fun i z hz=>(er i z hz).contMDiffWithinAt,fun P Ps iso=>trans P Ps iso⟩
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

/-- The charts for the area in the integral are restricted from the very
smooth structure whose cotangent rows read the original physical marks. -/
theorem the_native_angular_area_of_each_original_marked_component_is_in_the_actual_smooth_atlas_that_inverts_its_physical_cut_or_its_original_bifurcation_origin_at_that_mark
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
 {U:Set (edgeOf R.sectionSet)}{b:U→H.originalPhysicalSeparatedDoubleSurface}
 (dyn:NativeMixedLabelDynamics R P k U b)(uo:IsOpen U)(inside:doubleEdgeOf R⊆U)
 (owner:∀x:U,∀n:H.originalPhysicalSeparatedDoubleSurface,H.OriginalSignedCutRayOrigin (k x.val).1 (k x.val).2 n.val↔n=b x):
 let E:=edgeOf R.sectionSet;let I:=𝓘(ℝ,RealAnglePlane);let cut:=fun x:E=>x.val.point
 ∃ch:ChartedSpace RealAnglePlane E,letI :ChartedSpace RealAnglePlane E:=ch
 IsManifold I ∞ E ∧
 (∀x:E,x∉doubleEdgeOf R→witnessedPhysicalAngularReader cut x) ∧
 (∀x:E,x∈doubleEdgeOf R→∀q:E→M,(∀z:E,∀zu:z∈U,q z=(b ⟨z,zu⟩).val.point)→witnessedPhysicalAngularReader q x) ∧
 ∀c:edgeComponents R.sectionSet,let C:=c.val
   ∃co:IsOpen C,let room:TopologicalSpace.Opens E:=⟨C,co⟩
     letI :ChartedSpace RealAnglePlane C:=inferInstanceAs (ChartedSpace RealAnglePlane room)
     letI :MeasurableSpace C:=borel C;letI :BorelSpace C:=⟨rfl⟩
     ∃(B:ActualOriginalAngleMetricAtlas C)(μ:Measure C)(θ:StationaryFlow C),let K:=𝓘(ℝ,LabelPlane)
       IsManifold I ∞ C ∧ (∀s (y:C),(θ.eval s y).val=P s y.val) ∧
       ContMDiff (RModel.prod I) I ∞ (fun w:ℝ×C=>θ.eval w.1 w.2) ∧
       (∀l,ContMDiffOn I K ∞ (B.chart l) (B.chart l).source) ∧
       (∀l,ContMDiffOn K I ∞ (B.chart l).symm (B.chart l).target) ∧
       IsFiniteMeasure μ ∧ (∀l,μ.restrict (B.chart l).source=(B.localMeasure l).restrict (B.chart l).source) ∧
       (∀l z,z∈(B.chart l).target→0<B.realDensity l z) ∧
       (∀s,∃f:C≃ₜC,(∀y,f y=θ.eval s y) ∧ B.Isometry f) ∧ SamePhysicalReferenceChartCount θ.eval B μ:=by
 classical
 intro E I cut
 letI :MeasurableSpace E:=borel E;letI :BorelSpace E:=⟨rfl⟩
 obtain ⟨ch,A,γ,man,pos,sym,ps,iso,real,back,rows,ordinary,double⟩:=
   the_angular_isometry_atlas_of_the_actual_signed_degree_keeps_the_original_cut_reader_at_ordinary_points_and_the_given_material_origin_reader_at_its_double_points R dyn uo inside owner
 letI :ChartedSpace RealAnglePlane E:=ch
 letI :IsManifold I ∞ E:=man
 refine ⟨ch,man,ordinary,double,?_⟩
 intro c C
 let x₀:=c.property.choose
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
 obtain ⟨A₀,eq,G,pd,fw₀,bk₀,move⟩:=a_positive_intrinsic_original_angle_metric_in_the_given_written_smooth_atlas_produces_the_corresponding_positive_area_charts_smooth_in_that_same_structure γ G₀ pos sym F raw
   (fun i z hz u v=>rows i z (by rwa [←real i]) u v)
 obtain ⟨ν,nf,area⟩:=A₀.same_actual_label_area_exists
 letI :IsFiniteMeasure ν:=nf
 let φ:ℝ→E≃ₜE:=fun t=>
   {toFun:=P t,invFun:=P (-t),left_inv:=by intro y;rw [←dyn.add,neg_add_cancel,dyn.zero],
    right_inv:=by intro y;rw [←dyn.add,add_neg_cancel,dyn.zero],
    continuous_toFun:=(iso t).1.continuous,continuous_invFun:=(iso (-t)).1.continuous}
 have isom(t:ℝ):A₀.Isometry (φ t):=move (φ t) (iso t).1 (iso t).2
 letI :MeasurableSpace C:=borel C
 letI :BorelSpace C:=⟨rfl⟩
 obtain ⟨x,hx⟩:=c.property
 have cc:connectedComponent x=C:=hx
 have geom:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x
 have copen:IsClopen C:=cc ▸ geom.1
 have co:IsOpen C:=copen.isOpen
 have cp:IsCompact C:=cc ▸ geom.2.1
 letI :CompactSpace C:=isCompact_iff_compactSpace.mp cp
 letI :Nonempty C:=⟨⟨x,cc ▸ mem_connectedComponent⟩⟩
 letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
 letI :T2Space E:=inferInstanceAs (T2Space (edgeOf R.sectionSet))
 letI :T2Space C:=inferInstanceAs (T2Space ↥c.val)
 letI :CompactSpace E:=isCompact_iff_compactSpace.mp R.mixed.1
 letI :SecondCountableTopology E:=ChartedSpace.secondCountable_of_sigmaCompact RealAnglePlane (M:=E)
 letI :SecondCountableTopology C:=inferInstanceAs (SecondCountableTopology ↥c.val)
 letI :MetricSpace C:=TopologicalSpace.metrizableSpaceMetric C
 have keep(s:ℝ)(y:C):P s y.val∈C:=by
   have path:Continuous (fun t:ℝ=>P t y.val):=dyn.motion.comp (continuous_id.prodMk continuous_const)
   have stay : range (fun t:ℝ=>P t y.val) ⊆ connectedComponent y.val := (isPreconnected_range path).subset_connectedComponent ⟨0,dyn.zero y.val⟩
   exact copen.connectedComponent_subset y.property (stay ⟨s,rfl⟩)
 let Q:ℝ→C≃ₜC:=fun s=>
   {toFun:=fun p=>⟨P s p.val,keep s p⟩,invFun:=fun p=>⟨P (-s) p.val,keep (-s) p⟩,
    left_inv:=fun p=>Subtype.ext (by change P (-s) (P s p.val)=p.val; rw [←dyn.add,neg_add_cancel,dyn.zero]),
    right_inv:=fun p=>Subtype.ext (by change P s (P (-s) p.val)=p.val; rw [←dyn.add,add_neg_cancel,dyn.zero]),
    continuous_toFun:=((dyn.motion.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _),
    continuous_invFun:=((dyn.motion.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _)}
 have cont:Continuous (fun z:ℝ×C=>Q z.1 z.2):=(dyn.motion.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
 have idQ(y:C):Q 0 y=y:=Subtype.ext (dyn.zero _)
 have addQ(s t:ℝ)(y:C):Q (s+t) y=Q s (Q t y):=Subtype.ext (dyn.add s t y.val)
 obtain ⟨B,fw,bk,gram,isoC⟩:=restricting_the_original_physical_angular_atlas_to_an_open_label_part_preserves_its_exact_charts_gram_density_and_all_actual_preserving_isometries A₀ C co
 have positive(i:C)(z:LabelPlane)(hz:z∈(B.chart i).target):0<B.realDensity i z:=by
   change 0<Real.sqrt |(B.metric i z).det|
   rw [gram];exact pd i.val z (bk i z hz).1
 have Qi(t:ℝ):B.Isometry (Q t):=isoC (φ t) (Q t) (fun _=>rfl) (isom t)
 obtain ⟨μ,finite,area⟩:=B.same_actual_label_area_exists
 letI:IsFiniteMeasure μ:=finite
 let room:TopologicalSpace.Opens E:=⟨C,co⟩
 letI : ChartedSpace RealAnglePlane C:=inferInstanceAs (ChartedSpace RealAnglePlane room)
 letI : IsManifold I ∞ C:=inferInstanceAs (IsManifold I ∞ room)
 let K:=𝓘(ℝ,LabelPlane)
 let inc:=fun y:C=>(y.val:E)
 have iv:ContMDiff I I ∞ inc:=contMDiff_subtype_val (U:=room)
 let θ:StationaryFlow C:={eval:=fun t y=>Q t y,zero:=idQ,add:=addQ}
 have sm:ContMDiff (RModel.prod I) I ∞ (fun z:ℝ×C=>θ.eval z.1 z.2):=by
   apply (ContMDiff.subtypeVal_comp_iff (I:=RModel.prod I) (I':=I) room _).mp
   exact ps.comp (contMDiff_fst.prodMk (iv.comp contMDiff_snd))
 have forth(i:C):ContMDiffOn I K ∞ (B.chart i) (B.chart i).source:=by
   intro y hy
   have loc:=(B.chart i).map_source hy
   obtain ⟨zt,be⟩:=bk i _ loc
   have invy:(B.chart i).symm (B.chart i y)=y:=(B.chart i).left_inv hy
   rw [invy] at be
   have dom:y.val∈(A₀.chart i.val).source:=by rw [be];exact (A₀.chart i.val).map_target zt
   have orig:ContMDiffAt I K ∞ (A₀.chart i.val) y.val:=(fw₀ i.val).contMDiffAt ((A₀.chart i.val).open_source.mem_nhds dom)
   exact ((orig.comp y (iv y)).congr_of_eventuallyEq (Eventually.of_forall (fw i))).contMDiffWithinAt
 have back'(i:C):ContMDiffOn K I ∞ (B.chart i).symm (B.chart i).target:=by
   intro z hz
   have h:=(bk i z hz).1
   have orig:ContMDiffAt K I ∞ (A₀.chart i.val).symm z:=(bk₀ i.val).contMDiffAt ((A₀.chart i.val).open_target.mem_nhds h)
   have germ:(inc∘(B.chart i).symm)=ᶠ[𝓝 z](A₀.chart i.val).symm:=by
     filter_upwards [(B.chart i).open_target.mem_nhds hz] with w hw using (bk i w hw).2
   exact ((ContMDiffAt.subtypeVal_comp_iff room _ z).mp (orig.congr_of_eventuallyEq germ)).contMDiffWithinAt
 refine ⟨co,B,μ,θ,inferInstance,fun _ _=>rfl,sm,forth,back',finite,area,positive,fun t=>⟨Q t,fun _=>rfl,Qi t⟩,?_⟩
 intro a b ab h v hc vc slope i T inside smooth f fc K₀ kc target off
 exact a_single_original_chart_inverse_and_its_actual_angle_shift_on_the_same_radial_interval_have_the_same_physically_normalized_mass H B Q μ area cont idQ addQ Qi a b ab h v hc vc slope i (positive i) T inside smooth f fc K₀ kc target off
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_native_angular_area_of_each_original_marked_component_is_in_the_actual_smooth_atlas_that_inverts_its_physical_cut_or_its_original_bifurcation_origin_at_that_mark
