import C30RSeatEndsEachActualMixedEdgeLabelHasItsOwnPositivePhysicalMetricChartWithTheTrueCutOrTheSameUniqueTransportedBifurcationOriginAsAnchorR5
import TOD6_OTHER_END_ACTUAL_THE_TRUE_PULLBACK_OF_THE_ORIGINAL_SPACETIME_METRIC_TO_ANY_SINGLE_ACTUAL_SMOOTH_SECTION_HAS_ALL_ITS_PHYSICAL_BILINEAR_COEFFICIENTS_SMOOTH_ON_A_COMMON_NATIVE_OPEN_NEIGHBORHOOD_R2
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem gram_on_the_fixed_native_atlas
    {H:ClassificationInput (M:=M) (S:=S)} {E:Type*}[TopologicalSpace E]
    [ChartedSpace RealAnglePlane E][IsManifold 𝓘(ℝ,RealAnglePlane) ∞ E]
    (A:E→NativeMixedMetricRoom H E)(center:∀p,p∈(A p).chart.source)
    (selected:∀p,chartAt RealAnglePlane p=(A p).chart)
    (match':∀i j z,z∈(A i).chart.source → z∈(A j).chart.source → (A i).MatchesAt (A j) z):
    let I:=𝓘(ℝ,RealAnglePlane);
    ∃ γ:E→RealAnglePlane→L[ℝ]RealAnglePlane→L[ℝ]ℝ,
      (∀p v,v≠0→0<γ p v v) ∧ (∀p u v,γ p u v=γ p v u) ∧
      (∀i p,p∈(A i).chart.source→∀u v:RealAnglePlane,
          γ p u v=(A i).gram ((A i).chart p) (mfderiv I I (A i).chart p u) (mfderiv I I (A i).chart p v)) ∧
      (∀i y,y∈(A i).chart.target→∀u v:RealAnglePlane,
          γ ((A i).chart.symm y) (mfderiv I I (A i).chart.symm y u) (mfderiv I I (A i).chart.symm y v)=(A i).gram y u v) ∧
      ∀(i:E)(y:RealAnglePlane), y∈(A i).chart.target → ∀u v:RealAnglePlane,
        ContDiffAt ℝ ∞ (fun t:RealAnglePlane=>(A i).gram t u v) y:=by
  classical
  intro I
  let e:=fun i:E=>(A i).chart
  have chosen(i:E):e i=chartAt RealAnglePlane i:=(selected i).symm
  have co(i:E):ContMDiffOn I I ∞ (e i) (e i).source:=by rw [chosen i];exact contMDiffOn_chart (I:=I)
  have bo(i:E):ContMDiffOn I I ∞ (e i).symm (e i).target:=by rw [chosen i];exact contMDiffOn_chart_symm (I:=I)
  have cd(i p:E)(x:p∈(e i).source):MDifferentiableAt I I (e i) p:=((co i).contMDiffAt ((e i).open_source.mem_nhds x)).mdifferentiableAt (by simp)
  have bd(i:E)(y:RealAnglePlane)(x:y∈(e i).target):MDifferentiableAt I I (e i).symm y:=((bo i).contMDiffAt ((e i).open_target.mem_nhds x)).mdifferentiableAt (by simp)
  let γ : E → RealAnglePlane →L[ℝ] RealAnglePlane →L[ℝ] ℝ := fun p:E=>H.actualOrdinarySectionForm ((A p).write∘(e p)) p
  have own(p:E)(u v:RealAnglePlane):γ p u v=(A p).gram ((e p) p) (mfderiv I I (e p) p u) (mfderiv I I (e p) p v):=by
    have c:=center p
    have s:=((A p).smooth ((e p) p) ((e p).map_source c)).mdifferentiableAt (by simp)
    change H.g ((A p).write (e p p)) (mfderiv I STModel ((A p).write∘e p) p u) (mfderiv I STModel ((A p).write∘e p) p v)=_
    have du:=mfderiv_comp_apply (I:=I) (I':=I) (I'':=STModel) p s (cd p p c) (u:TangentSpace I p)
    have dv:=mfderiv_comp_apply (I:=I) (I':=I) (I'':=STModel) p s (cd p p c) (v:TangentSpace I p)
    exact congrArg₂ (fun a b=>H.g ((A p).write (e p p)) a b) du dv
  have positive(p:E)(v:RealAnglePlane)(live:v≠0):0<γ p v v:=by
    have c:p∈(e p).source:=center p
    have g:(e p).symm∘(e p)=ᶠ[𝓝 p]id:=((e p).open_source.eventually_mem c).mono (fun _ ha=>(e p).left_inv ha)
    have d:=(g.mfderiv_eq (I:=I) (I':=I))
    rw [mfderiv_comp p (bd p _ ((e p).map_source c)) (cd p p c),mfderiv_id] at d
    have back:mfderiv I I (e p).symm (e p p) (mfderiv I I (e p) p v)=v:=congrArg (fun L:RealAnglePlane→L[ℝ]RealAnglePlane=>L v) d
    have nz:mfderiv I I (e p) p v≠0:=by
      intro bad
      let L : RealAnglePlane →L[ℝ] RealAnglePlane := mfderiv I I (e p).symm (e p p)
      let K : RealAnglePlane →L[ℝ] RealAnglePlane := mfderiv I I (e p) p
      have r : L (K v) = v := back
      have z : K v = (0 : RealAnglePlane) := bad
      exact live (r.symm.trans ((congrArg (fun w : RealAnglePlane => L w) z).trans L.map_zero))
    rw [own]
    exact (A p).positive _ ((e p).map_source c) _ nz
  have same(i p:E)(ix:p∈(e i).source)(u v:RealAnglePlane):
      γ p u v=(A i).gram (e i p) (mfderiv I I (e i) p u) (mfderiv I I (e i) p v):=by
    have px:p∈(e p).source:=center p
    let T:=(e p).symm.trans (e i);let y:=e p p
    have price:=match' p i p px ix
    have st:MDifferentiableAt I I T y:=(contMDiffAt_iff_contDiffAt.mpr price.1).mdifferentiableAt (by simp)
    have g: T∘(e p)=ᶠ[𝓝 p] e i:=((e p).open_source.eventually_mem px).mono (fun z h=>congrArg (e i) ((e p).left_inv h))
    have d(a:RealAnglePlane):fderiv ℝ T y (mfderiv I I (e p) p a)=mfderiv I I (e i) p a:=by
      have m:=congrArg (fun L:RealAnglePlane→L[ℝ]RealAnglePlane=>L a) (g.mfderiv_eq (I:=I) (I':=I))
      have j:=mfderiv_comp_apply p st (cd p p px) (a:TangentSpace I p)
      rw [mfderiv_eq_fderiv (f:=T)] at j
      exact j.symm.trans m
    have q:=price.2.2 (mfderiv I I (e p) p u) (mfderiv I I (e p) p v)
    rw [own]
    exact q.trans (congrArg₂ ((A i).gram (e i p)) (d u) (d v))
  have inverse(i:E)(y:RealAnglePlane)(hy:y∈(e i).target)(u:RealAnglePlane):
      mfderiv I I (e i) ((e i).symm y) (mfderiv I I (e i).symm y u)=u:=by
    have g:(e i)∘(e i).symm=ᶠ[𝓝 y] id:=((e i).open_target.eventually_mem hy).mono (fun z h=>(e i).right_inv h)
    have d:=g.mfderiv_eq (I:=I) (I':=I)
    rw [mfderiv_comp y (cd i _ ((e i).map_target hy)) (bd i y hy),mfderiv_id] at d
    exact congrArg (fun L:RealAnglePlane→L[ℝ]RealAnglePlane=>L u) d
  refine ⟨γ,positive,fun p u v=>actualMetric_symmetry H.g H.lorentz _ _ _,same,?_,?_⟩
  · intro i y hy u v
    change γ ((e i).symm y) (mfderiv I I (e i).symm y u) (mfderiv I I (e i).symm y v) = (A i).gram y u v
    let L : RealAnglePlane →L[ℝ] RealAnglePlane := mfderiv I I (e i).symm y
    let K : RealAnglePlane →L[ℝ] RealAnglePlane := mfderiv I I (e i) ((e i).symm y)
    have hrow := same i ((e i).symm y) ((e i).map_target hy) (L u) (L v)
    have a : K (L u) = u := inverse i y hy u
    have b : K (L v) = v := inverse i y hy v
    have z := (e i).right_inv hy
    exact hrow.trans ((congrArg₂ ((A i).gram ((e i) ((e i).symm y))) a b).trans
      (congrArg (fun p : RealAnglePlane => (A i).gram p u v) z))
  · intro i y hy u v
    have around:∀ᶠ z:RealAnglePlane in 𝓝 y,ContMDiffAt I STModel ∞ (A i).write z:=
      ((e i).open_target.eventually_mem hy).mono (fun z h=>(A i).smooth z h)
    exact (H.the_true_bilinear_pullback_of_the_original_metric_to_a_genuine_common_open_smooth_section_is_smooth_to_every_order_on_one_actual_neighborhood_simultaneously_for_all_native_vector_slots (A i).write y around).self_of_nhds u v

/-- Install the actual original native chart at every point of the full
mixed finite edge. The metric at p comes directly from the original
four-dimensional g, written in that physical room's own surface.
The overlap computation makes this definition independent of which
physical room was used, even when two adjacent rooms use different
spacetime events on the same affine generator. Its written coefficients
are C-infinity on each entire open chart target. -/
theorem the_actual_mixed_edge_of_the_original_degree_section_carries_one_smooth_positive_symmetric_angular_metric_with_its_genuine_physical_cut_and_origin_readings_in_all_native_coordinates
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H):
    let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface;let I:=𝓘(ℝ,RealAnglePlane)
    let cut:=fun x:E=>x.val.point
    ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
      IsOpen U ∧ doubleEdgeOf R⊆U ∧ (∀t z,P t z∈U↔z∈U) ∧
      (∀v:U,∀n:X,H.OriginalSignedCutRayOrigin (k v.val).1 (k v.val).2 n.val↔n=b v) ∧
      (∀v:U,∀s,∀w:U,w.val=P s v.val→b w=H.originalDoubleKillingLabel s (b v)) ∧
      NativeMixedLabelDynamics R P k U b ∧
      let orig:=fun v:E=>if h:v∈U then (b ⟨v,h⟩).val.point else cut v
      ∃(A:E→NativeMixedMetricRoom H E)(ch:ChartedSpace RealAnglePlane E),
        let _ :ChartedSpace RealAnglePlane E:=ch
        ∃γ:E→RealAnglePlane→L[ℝ]RealAnglePlane→L[ℝ]ℝ,IsManifold I ∞ E ∧
          (∀p,chartAt RealAnglePlane p=(A p).chart) ∧
          (∀p,(A p).anchor=cut ∨ (A p).anchor=orig) ∧ (∀p,p∈doubleEdgeOf R→(A p).anchor=orig) ∧
          (∀p,(p∈doubleEdgeOf R→(A p).anchor=orig ∧ (A p).chart.source⊆U) ∧
            (p∉doubleEdgeOf R→(A p).anchor=cut ∧ ∃sg:Bool,∀z∈(A p).chart.source,cut z∈(if sg then H.Hplus else H.Hminus))) ∧
          (∀p v,v≠0→0<γ p v v) ∧ (∀p v z,γ p v z=γ p z v) ∧
          (∀i p,p∈(A i).chart.source→∀u v:RealAnglePlane,
            γ p u v=(A i).gram ((A i).chart p) (mfderiv I I (A i).chart p u) (mfderiv I I (A i).chart p v)) ∧
          (∀i y,y∈(A i).chart.target→∀u v:RealAnglePlane,
            γ ((A i).chart.symm y) (mfderiv I I (A i).chart.symm y u) (mfderiv I I (A i).chart.symm y v)=(A i).gram y u v) ∧
          ∀(i:E)(y:RealAnglePlane), y∈(A i).chart.target → ∀u v:RealAnglePlane,
            ContDiffAt ℝ ∞ (fun t:RealAnglePlane=>(A i).gram t u v) y:=by
  classical
  intro E X I cut
  obtain ⟨P,k,U,b,op,cover,inv,owner,equiv,dyn,A,cent,corner,kind,match'⟩:=
    all_true_mixed_section_marks_have_one_centered_family_of_positive_physical_screens_and_every_overlap_preserves_the_entire_original_bilinear_form R
  refine ⟨P,k,U,b,op,cover,inv,owner,equiv,dyn,?_⟩
  intro orig
  let e:=fun x:E=>(A x).chart
  obtain ⟨ch,man,_,selected⟩:=the_actual_centered_angle_atlas_can_install_exactly_its_own_native_chart_at_each_original_label e (fun p=>(cent p).1) (by
    intro i j y hy
    let x:=(e i).symm y
    have ix:x∈(e i).source:=(e i).map_target hy.1
    have jx:x∈(e j).source:=hy.2
    have xy:(e i) x=y:=(e i).right_inv hy.1
    exact ⟨(e i).symm.trans (e j),Filter.EventuallyEq.rfl,xy ▸ (match' i j x ix jx).1⟩)
  let _ :ChartedSpace RealAnglePlane E:=ch
  letI :IsManifold I ∞ E:=man
  obtain ⟨γ,pos,sym,localRead,invRead,sm⟩ :=
    gram_on_the_fixed_native_atlas A (fun p=>(cent p).1) (fun p=>(selected p).2) match'
  exact ⟨A,ch,γ,man,fun p=>(selected p).2,fun p=>(cent p).2,corner,kind,pos,sym,localRead,invRead,sm⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_mixed_edge_of_the_original_degree_section_carries_one_smooth_positive_symmetric_angular_metric_with_its_genuine_physical_cut_and_origin_readings_in_all_native_coordinates
