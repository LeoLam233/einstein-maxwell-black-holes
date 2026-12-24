import C30RSeatEndsRiemannianAction
import C30RSeatEndsOriginalOriginAtlas
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The two actual ordinary strata in an arbitrary compact mixed finite
edge, not the two complete connected components of a pure-end theorem. -/
def ordinaryActualMarkRoom {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(up:Bool):Set (edgeOf R.sectionSet):=
  {l|l.val.point∉(if up then H.HminusClosed else H.HplusClosed)}

/-- The full physical ordinary atlas on each open sign stratum of the
original mixed edge. The two coordinate derivatives of each writer pull g
back to a positive definite metric on its whole open target, so at a
neighboring true corner this VERY same arbitrary chart may be compared
with the genuine null foot. Compactness, invariance and preconnectedness
of the ordinary stratum are not needed. -/
theorem the_two_open_ordinary_parts_of_the_raw_mixed_finite_edge_have_their_own_genuine_smooth_screens_and_every_native_writer_has_a_positive_physical_gram_on_its_whole_target
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(up:Bool):
    let E:=edgeOf R.sectionSet;let C:=ordinaryActualMarkRoom R up
    let q:=fun x:C=>x.val.val.point;let J:=if up then H else H.horizonTimeReverse;let I:=𝓘(ℝ,ℝ×ℝ)
    IsOpen C ∧ (∀x:C,q x∈(if up then H.Hplus else H.Hminus)) ∧
    ∃(A:(i:C)→OriginalNormalizedSmoothNullLeafRoom J (q i))(e:C→OpenPartialHomeomorph C (ℝ×ℝ))
      (B:ChartedSpace (ℝ×ℝ) C),letI :ChartedSpace (ℝ×ℝ) C:=B
      IsManifold I ∞ C ∧ (∀i,chartAt (ℝ×ℝ) i=e i) ∧ ContMDiff I STModel ∞ q ∧
      (∀i x,x∈(e i).source→(e i) x=((A i).read (q x)).2.1 ∧ ContMDiffAt STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) ∞ (A i).read (q x)) ∧
      ∀i y,y∈(e i).target→let w:=q∘(e i).symm
        ContMDiffAt I STModel ∞ w y ∧ ∀v:ℝ×ℝ,v≠0→0<H.g (w y) (mfderiv I STModel w y v) (mfderiv I STModel w y v):=by
  classical
  intro E C q J I
  let loc:=fun l:E=>l.val.point
  have lc:Continuous loc:=OriginalExteriorSideGerm.point_continuous.comp continuous_subtype_val
  have oc:IsOpen C:=by
    cases up
    · exact ((isClosed_frontier:IsClosed H.HplusClosed).preimage lc).isOpen_compl
    · exact ((isClosed_frontier:IsClosed H.HminusClosed).preimage lc).isOpen_compl
  have edge:=the_actual_finite_horizon_edge_lies_on_the_two_original_closed_horizons R
  have ord(x:C):q x∈(if up then H.Hplus else H.Hminus):=by
    have closed:=original_actual_side_germ_base_point_in_exterior_closure H.outside x.val.val
    have side:=edge _ x.val.property
    have back:q x∉(if up then H.HminusClosed else H.HplusClosed):=x.property
    cases up
    · change q x∈H.Hminus
      have outside:q x∉H.HplusClosed:=back
      have cl:q x∈closure (chronoPast H.g H.timeDirection H.saturatedEnd):=closure_mono (show H.outside⊆_ from fun _ h=>h.1) closed
      refine ⟨side.resolve_left outside,?_⟩
      by_contra no;exact outside ⟨cl,fun t=>no (interior_subset t)⟩
    · change q x∈H.Hplus
      have outside:q x∉H.HminusClosed:=back
      have cl:q x∈closure (chronoFuture H.g H.timeDirection H.saturatedEnd):=closure_mono (show H.outside⊆_ from fun _ h=>h.2) closed
      refine ⟨side.resolve_right outside,?_⟩
      by_contra no;exact outside ⟨cl,fun t=>no (interior_subset t)⟩
  have ofJ(x:C):q x∈J.Hplus:=by
    have h:=ord x
    cases up
    · exact ⟨H.horizonTimeReverse_future_horizon.symm ▸ h.1,H.horizonTimeReverse_chronoFuture.symm ▸ h.2⟩
    · exact h
  have same:J.g=H.g:=by cases up <;> rfl
  obtain ⟨A,e,cent,src,base,once⟩ := H.the_actual_ordinary_R20_component_has_its_own_physical_centered_screens
    R.sectionSet R.closed R.connected R.nonempty R.mixed C oc up ord
  let r:=fun i:C=>fun p:M=>((A i).read p).2.1
  have tgt:=the_native_writers_of_one_physical_label_surface_are_smooth_throughout_every_centered_screen_when_the_true_writers_are_smooth_at_their_own_centres_and_once_differentiable_on_their_own_full_targets
    q e r cent (fun i x h=>⟨(src i x h).1.symm,
      (show ContMDiffAt 𝓘(ℝ,OriginalGeneratorTubeParameters) 𝓘(ℝ,ℝ×ℝ) ∞
        (fun z:OriginalGeneratorTubeParameters=>z.2.1) ((A i).read (q x)) from
        contMDiffAt_iff_contDiffAt.mpr ((contDiff_fst.comp contDiff_snd).contDiffAt)).comp _ (src i x h).2⟩) base once
  have overlap_read (i j:C)(y:ℝ×ℝ)(hy:y∈((e i).symm.trans (e j)).source):
      ∃f:(ℝ×ℝ)→ℝ×ℝ,(fun u=>(e j) ((e i).symm u))=ᶠ[𝓝 y]f ∧ ContDiffAt ℝ ∞ f y := by
    have hi:y∈(e i).target:=hy.1
    have hj:(e i).symm y∈(e j).source:=hy.2
    let Q:=q∘(e i).symm
    let f:=fun v:ℝ×ℝ=>((A j).read (Q v)).2.1
    have ct:ContinuousAt (e i).symm y:=(e i).symm.continuousOn.continuousAt ((e i).open_target.mem_nhds hi)
    have around:∀ᶠ z in 𝓝 y,(e i).symm z∈(e j).source:=ct.preimage_mem_nhds ((e j).open_source.mem_nhds hj)
    have ss:ContDiffAt ℝ ∞ (((A j).read)∘Q) y:=contMDiffAt_iff_contDiffAt.mp ((src j _ hj).2.comp y (tgt i _ hi))
    exact ⟨f,around.mono (fun z h=>(src j _ h).1.symm),ss.snd.fst⟩
  obtain ⟨B,man,_,chart⟩:=the_actual_centered_angle_atlas_can_install_exactly_its_own_native_chart_at_each_original_label e cent overlap_read
  letI :ChartedSpace (ℝ×ℝ) ↥C:=B
  letI :IsManifold I ∞ ↥C:=man
  have ch(i:C):chartAt (ℝ×ℝ) i=e i:=(chart i).2
  have forward(i x:C)(hx:x∈(e i).source):ContMDiffAt I I ∞ (e i) x:=by
    rw [←ch i] at hx ⊢
    exact (contMDiffOn_chart (I:=I) (x:=i)).contMDiffAt ((chartAt _ i).open_source.mem_nhds hx)
  have backward(i:C)(y:ℝ×ℝ)(hy:y∈(e i).target):ContMDiffAt I I ∞ (e i).symm y:=by
    rw [←ch i] at hy ⊢
    exact (contMDiffOn_chart_symm (I:=I) (x:=i)).contMDiffAt ((chartAt _ i).open_target.mem_nhds hy)
  have phys:ContMDiff I STModel ∞ q:=by
    intro i
    have g:q=ᶠ[𝓝 i] (q∘(e i).symm)∘(e i):=((e i).open_source.eventually_mem (cent i)).mono (fun z hz=>congrArg q ((e i).left_inv hz).symm)
    have z₀ : ContMDiffAt I STModel ∞ (q ∘ (e i).symm) ((e i) i) := tgt i _ ((e i).map_source (cent i))
    have z₁ : ContMDiffAt I I ∞ ((e i) : C → ℝ × ℝ) i := forward i i (cent i)
    have z₂ : ContMDiffAt I STModel ∞ ((q∘(e i).symm)∘(e i)) i := z₀.comp i z₁
    exact z₂.congr_of_eventuallyEq g
  have pos:=@ClassificationInput.the_true_section_form_of_the_centered_ordinary_finite_edge_is_positive_definite_because_its_native_angle_derivative_is_the_invertible_actual_chart_row
    M S _ _ _ _ _ _ J ↥C _ B man q ofJ A e ch (fun i x h=>(src i x h).1) phys
  refine ⟨oc,ord,A,e,B,man,ch,phys,fun i x h=>⟨(src i x h).1.symm,(src i x h).2⟩,?_⟩
  intro i y hy w
  refine ⟨tgt i y hy,?_⟩
  intro v non
  let x:↥C:=(e i).symm y
  have sx:x∈(e i).source:=(e i).map_target hy
  have bk:=backward i y hy
  have fw:=forward i x sx
  have idg:(e i)∘(e i).symm=ᶠ[𝓝 y] id:=((e i).open_target.eventually_mem hy).mono (fun z hz=>(e i).right_inv hz)
  have dx:mfderiv I I (e i) x (mfderiv I I (e i).symm y v)=v:=by
    have eq:(mfderiv I I ((e i)∘(e i).symm) y v:ℝ×ℝ)=(mfderiv I I (id:(ℝ×ℝ)→(ℝ×ℝ)) y v:ℝ×ℝ):=
      congrArg (fun D:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)=>D v) idg.mfderiv_eq
    rw [mfderiv_id] at eq
    exact (mfderiv_comp_apply y (fw.mdifferentiableAt (by simp)) (bk.mdifferentiableAt (by simp)) (v:TangentSpace I y)).symm.trans eq
  have nz:mfderiv I I (e i).symm y v≠0:=fun h=>non (by rw [←dx,h,map_zero];rfl)
  have p:=pos x _ nz
  change 0<J.g (q x) (mfderiv I STModel q x _) (mfderiv I STModel q x _) at p
  rw [same] at p
  change 0<H.g (q x) (mfderiv I STModel (q∘(e i).symm) y v) (mfderiv I STModel (q∘(e i).symm) y v)
  have dx' : (mfderiv I STModel (q ∘ (e i).symm) y v : SpaceTimeModel) =
      mfderiv I STModel q x (mfderiv I I (e i).symm y v) :=
    mfderiv_comp_apply y ((phys x).mdifferentiableAt (by simp)) (bk.mdifferentiableAt (by simp)) (v : TangentSpace I y)
  simpa only [dx'] using p
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_two_open_ordinary_parts_of_the_raw_mixed_finite_edge_have_their_own_genuine_smooth_screens_and_every_native_writer_has_a_positive_physical_gram_on_its_whole_target
