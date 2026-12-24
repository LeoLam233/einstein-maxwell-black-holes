import TOD6_OTHER_END_ACTUAL_A_COMPACT_HAUSDORFF_LABEL_SURFACE_PAYS_ITS_OWN_FINITE_CLOSED_CHART_CORES_AND_GLOBALIZES_THE_LOCAL_ACTION_IN_EVERY_ORIGINAL_CHART_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Extend a chart reading only as a function. Its continuity is used precisely opN the original
open chart, never at an artificial boundary of this totalization. -/
private noncomputable def actualLiftInOpen {A:Type*}(O:Set A)(default:O)(x:A):O:=by
  classical
  exact if h:x∈O then ⟨x,h⟩ else default

private theorem actualLiftInOpen_val {A:Type*}(O:Set A)(default:O)(x:A)(hx:x∈O):
    (actualLiftInOpen O default x).val=x:=by
  classical
  simp only [actualLiftInOpen,dif_pos hx]

private theorem actualLiftInOpen_cont {A:Type*}[TopologicalSpace A](O:Set A)(op:IsOpen O)(default:O)(x:A)(hx:x∈O):
    ContinuousAt (actualLiftInOpen O default) x:=by
  apply tendsto_subtype_rng.mpr
  have eq:(fun a:A=>(actualLiftInOpen O default a).val)=ᶠ[𝓝 x] id:=
    (show ∀ᶠ a in 𝓝 x,a∈O from op.mem_nhds hx).mono (fun a ha=>actualLiftInOpen_val O default a ha)
  have t:Tendsto id (𝓝 x) (𝓝 (actualLiftInOpen O default x).val):=by
    rw [actualLiftInOpen_val O default x hx];exact tendsto_id
  exact t.congr' eq.symm

/-- Actual corner motion: its initial open set of labels, its domain of admissible
stationary times and its smaller origin-registration room are three different sets. -/
theorem actual_local_motion_of_the_separated_double_foot_chart_has_a_total_representative_on_the_same_open_set_of_true_section_labels
    {X:Type*}[TopologicalSpace X](O:Set X)(op:IsOpen O)(u₀:O)(T:Set O)(ot:IsOpen T)(tu:u₀∈T)
    (Ω:Set (ℝ×O))(oΩ:IsOpen Ω)(allZero:∀u:O,((0:ℝ),u)∈Ω)
    (P:Ω→O)(ct:Continuous P)(p0:∀z:Ω,z.val.1=0→P z=z.val.2)
    (rel:ℝ→X→X→Prop)(law:∀z:Ω,z.val.2∈T→P z∈T→ rel z.val.1 z.val.2.val (P z).val):
    ∃W:Set X,IsOpen W ∧ u₀.val∈W ∧ ∃(J:W→O)(F:ℝ×X→X),
      (∀u:W,(J u).val=u.val ∧ J u∈T) ∧
      ∀x∈W,F (0,x)=x ∧ (∀ᶠ a:ℝ×X in 𝓝 (0,x),ContinuousAt F a) ∧ ∀ᶠ a:ℝ×X in 𝓝 (0,x),rel a.1 a.2 (F a):=by
  classical
  let lift:=actualLiftInOpen O u₀
  let w₀:Ω:=⟨(0,u₀),allZero u₀⟩
  let ad:=actualLiftInOpen Ω w₀
  let input:=fun z:ℝ×X=>(z.1,lift z.2)
  let receive:=fun z:ℝ×X=>P (ad (input z))
  let F:=fun z:ℝ×X=>(receive z).val
  let W:Set X:={x|x∈O ∧ lift x∈T}
  have wc:IsOpen W:=by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨xo,xt⟩
    exact (show ∀ᶠ a in 𝓝 x,a∈O from op.mem_nhds xo).and ((actualLiftInOpen_cont O op u₀ x xo).eventually (ot.mem_nhds xt))
  have iz:lift u₀.val=u₀:=Subtype.ext (actualLiftInOpen_val O u₀ _ u₀.property)
  have wu:u₀.val∈W:=⟨u₀.property,iz.symm ▸ tu⟩
  let J:=fun u:W=>lift u.val
  refine ⟨W,wc,wu,J,F,fun u=>⟨actualLiftInOpen_val O u₀ _ u.property.1,u.property.2⟩,?_⟩
  intro x hx
  have zo:input (0,x)∈Ω:=allZero (lift x)
  have ac:ContinuousAt input (0,x):=continuous_fst.continuousAt.prodMk ((actualLiftInOpen_cont O op u₀ x hx.1).comp (f:=Prod.snd) (g:=lift) continuous_snd.continuousAt)
  have bc:ContinuousAt (fun a:ℝ×X=>ad (input a)) (0,x):=(actualLiftInOpen_cont Ω oΩ w₀ _ zo).comp ac
  have rc:ContinuousAt receive (0,x):=ct.continuousAt.comp bc
  have rz:receive (0,x)=lift x:=by
    have eq:(ad (input (0,x))).val=input (0,x):=actualLiftInOpen_val Ω w₀ _ zo
    exact (p0 _ (congrArg Prod.fst eq)).trans (congrArg Prod.snd eq)
  have fc:∀ᶠ a:ℝ×X in 𝓝 (0,x),ContinuousAt F a:=by
    filter_upwards [ac.eventually (oΩ.mem_nhds zo),continuous_snd.continuousAt.eventually (op.mem_nhds hx.1)] with a am ao
    have ic:ContinuousAt input a:=continuous_fst.continuousAt.prodMk ((actualLiftInOpen_cont O op u₀ a.2 ao).comp (f:=Prod.snd) (g:=lift) continuous_snd.continuousAt)
    have dc:ContinuousAt (fun z:ℝ×X=>ad (input z)) a:=(actualLiftInOpen_cont Ω oΩ w₀ _ am).comp ic
    exact (continuous_subtype_val.comp ct).continuousAt.comp dc
  refine ⟨(congrArg Subtype.val rz).trans (actualLiftInOpen_val O u₀ _ hx.1),fc,?_⟩
  have arrival:receive (0,x)∈T:=rz.symm ▸ hx.2
  filter_upwards [ac.eventually (oΩ.mem_nhds zo),continuous_snd.continuousAt.eventually (wc.mem_nhds hx),rc.eventually (ot.mem_nhds arrival)] with a ok start stop
  have accepted:(ad (input a)).val=input a:=actualLiftInOpen_val Ω w₀ _ ok
  have first:(ad (input a)).val.1=a.1:=congrArg Prod.fst accepted
  have second:(ad (input a)).val.2=lift a.2:=congrArg Prod.snd accepted
  have z:=law (ad (input a)) (second.symm ▸ start.2) stop
  rw [first,second,show (lift a.2).val=a.2 from actualLiftInOpen_val O u₀ _ start.1] at z
  exact z

/-- Ordinary case. Shrink once about the original angle and time zero; because the shrink is
open, the same local laws hold near every zero-time point of the resulting section room. -/
theorem actual_local_ordinary_screen_motion_and_its_physical_generator_reading_transfer_to_a_single_open_subroom_of_section_labels
    {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y](O:Set Y)(N:Set X)(oo:IsOpen O)(opN:IsOpen N)
    (i:O≃ₜN)(y₀:O)(R:Y→X)(rr:∀y:O,R y.val=(i y).val)
    (P:ℝ×Y→Y)(mark:X→Prop)(rel:ℝ→X→X→Prop)
    (zero:∀ᶠ y in 𝓝 y₀.val,P (0,y)=y)
    (pc:∀ᶠ a:ℝ×Y in 𝓝 (0,y₀.val),ContinuousAt P a)
    (pay:∀ᶠ a:ℝ×Y in 𝓝 (0,y₀.val),mark (R a.2) ∧ rel a.1 (R a.2) (R (P a))):
    ∃W:Set X,IsOpen W ∧ (i y₀).val∈W ∧ W⊆N ∧ (∀x∈W,mark x) ∧
     ∃F:ℝ×X→X,∀x∈W,F (0,x)=x ∧ (∀ᶠ a:ℝ×X in 𝓝 (0,x),ContinuousAt F a) ∧ ∀ᶠ a:ℝ×X in 𝓝 (0,x),rel a.1 a.2 (F a):=by
  classical
  let u₀:=i y₀
  let lift:=actualLiftInOpen N u₀
  let A:=fun x:X=>(i.symm (lift x)).val
  have ac(x:X)(hx:x∈N):ContinuousAt A x:=(continuous_subtype_val.comp i.symm.continuous).continuousAt.comp (actualLiftInOpen_cont N opN u₀ x hx)
  have ar(x:X)(hx:x∈N):R (A x)=x:=by
    change R (i.symm (lift x)).val=x
    rw [rr,i.apply_symm_apply];exact actualLiftInOpen_val N u₀ x hx
  have rc(y:Y)(hy:y∈O):ContinuousAt R y:=by
    let liftY:=actualLiftInOpen O y₀
    let V:=fun a:Y=>(i (liftY a)).val
    have vc:ContinuousAt V y:=(continuous_subtype_val.comp i.continuous).continuousAt.comp (actualLiftInOpen_cont O oo y₀ y hy)
    apply vc.congr_of_eventuallyEq
    filter_upwards [oo.mem_nhds hy] with b hb
    exact (congrArg R (actualLiftInOpen_val O y₀ b hb).symm).trans (rr (liftY b))
  obtain ⟨G,good,og,atg⟩:=_root_.mem_nhds_iff.mp (pc.and pay)
  obtain ⟨S,atZero,os,ats⟩:=_root_.mem_nhds_iff.mp zero
  let L:Set Y:=(O∩S)∩(fun y:Y=>((0:ℝ),y)) ⁻¹' G
  have ol:IsOpen L:=(oo.inter os).inter (og.preimage (continuous_const.prodMk continuous_id))
  let W:Set X:={x|x∈N ∧ A x∈L}
  have ow:IsOpen W:=by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨nx,px⟩
    exact (show ∀ᶠ a in 𝓝 x,a∈N from opN.mem_nhds nx).and ((ac x nx).eventually (ol.mem_nhds px))
  have i₀:lift u₀.val=u₀:=Subtype.ext (actualLiftInOpen_val N u₀ _ u₀.property)
  have a₀:A u₀.val=y₀.val:=by change (i.symm (lift (i y₀).val)).val=y₀.val;rw [i₀,i.symm_apply_apply]
  have atw:u₀.val∈W:=⟨u₀.property,a₀.symm ▸ (show y₀.val∈L from ⟨⟨y₀.property,ats⟩,atg⟩)⟩
  let input:=fun z:ℝ×X=>(z.1,A z.2)
  let F:=fun z:ℝ×X=>R (P (input z))
  refine ⟨W,ow,atw,fun _ h=>h.1,?_,F,?_⟩
  · intro x hx
    have m:= (good hx.2.2).2.1
    change mark (R (A x)) at m
    rw [ar x hx.1] at m;exact m
  · intro x hx
    have init:P (input (0,x))=A x:=atZero hx.2.1.2
    have ic:ContinuousAt input (0,x):=continuous_fst.continuousAt.prodMk ((ac x hx.1).comp (f:=Prod.snd) (g:=A) continuous_snd.continuousAt)
    have motion:ContinuousAt (fun z:ℝ×X=>P (input z)) (0,x):=(good hx.2.2).1.comp (f:=input) (g:=P) ic
    have startO:P (input (0,x))∈O:=by rw [init]; exact hx.2.1.1
    have all:∀ᶠ a:ℝ×X in 𝓝 (0,x),ContinuousAt F a:=by
      filter_upwards [ic.eventually (og.mem_nhds hx.2.2),motion.eventually (oo.mem_nhds startO),continuous_snd.continuousAt.eventually (opN.mem_nhds hx.1)] with a ha hit ax
      have base:ContinuousAt input a:=continuous_fst.continuousAt.prodMk ((ac a.2 ax).comp (f:=Prod.snd) (g:=A) continuous_snd.continuousAt)
      exact (rc _ hit).comp (f:=P∘input) (g:=R) ((good ha).1.comp (f:=input) (g:=P) base)
    refine ⟨(congrArg R init).trans (ar x hx.1),all,?_⟩
    filter_upwards [ic.eventually (og.mem_nhds hx.2.2),continuous_snd.continuousAt.eventually (opN.mem_nhds hx.1)] with a ok nx
    have v:rel a.1 (R (A a.2)) (F a):=(good ok).2.2
    rw [ar a.2 nx] at v;exact v
end
end EMClassification
#print axioms EMClassification.actual_local_ordinary_screen_motion_and_its_physical_generator_reading_transfer_to_a_single_open_subroom_of_section_labels
