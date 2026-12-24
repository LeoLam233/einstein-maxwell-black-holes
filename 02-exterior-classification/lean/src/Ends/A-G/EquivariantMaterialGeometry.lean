import C30RSeatEndsTransportedMaterialImmersion
import C30RSeatEndsZeroMaterialTangentRank
import C30RSeatEndsMaterialTangentInAtlas
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The smooth stationary affine cocycle and true mark give immersion of
the whole *physical* sheet. The only initial rank argument is made on the
actual marked cut with its positive screen and nonzero null generator.
Possible noninjectivity of its ambient event map is not discarded. -/
theorem the_original_positive_affine_reads_and_initial_physical_null_jet_turn_the_entire_reached_stationary_sheet_into_a_true_smooth_spacetime_immersion
    {X:Type*}[TopologicalSpace X][ChartedSpace (ℝ×ℝ) X][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ X]
    (H:ClassificationInput (M:=M) (S:=S))(up:Bool)(P:ℝ→X→X)(B:ℝ→X→ℝ×ℝ)(L:X→M×SpaceTimeModel)
    (pz:∀x,P 0 x=x)(pg:∀s t x,P (s+t) x=P s (P t x))
    (ps:ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) 𝓘(ℝ,ℝ×ℝ) ∞ (fun w:ℝ×X=>P w.1 w.2))
    (bs:ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) (RModel.prod RModel) ∞ (fun w:ℝ×X=>B w.1 w.2))
    (bz:∀x,B 0 x=(0,1))(bg:∀s t x,B (s+t) x=affinePairComposition (B s (P t x)) (B t x))
    (read:∀s x,ActualAffineRead H (L (P s x)) (H.stationaryPhase (orientedStationaryTime up s) (L x)) (B s x))
    (qs:ContMDiff 𝓘(ℝ,ℝ×ℝ) STModel ∞ (fun y=>(L y).1))
    (pos:∀x (v:ℝ×ℝ),v≠0→let D:=mfderiv 𝓘(ℝ,ℝ×ℝ) STModel (fun y=>(L y).1) x v;0<H.g (L x).1 D D)
    (null:∀x,H.g (L x).1 (L x).2 (L x).2=0 ∧ (L x).2≠0)
    (seed:∀i,let a:=chartAt (ℝ×ℝ) i; a i=0 ∧
          ContDiffAt ℝ ∞ (fun y:ℝ×ℝ=>phaseIn (L i).1 (L (a.symm y))) 0 ∧
          ∀ᶠ y:ℝ×ℝ in 𝓝 0,(L (a.symm y)).1∈(extChartAt STModel (L i).1).source):
    let I:=𝓘(ℝ,ℝ×ℝ);let K:=RModel.prod I
    let d:=fun s x=>B s (P (-s) x);let Ω:=SweptAffineSet d;let G:=sweptAffineMovement P d
    let J:=fun w:ℝ×X=>(H.originalCenteredAffinePhase (L w.2) w.1).1
    IsOpen Ω →
     (∀w∈Ω,ContMDiffAt K STModel ∞ J w ∧ Injective (mfderiv K STModel J w)) ∧
     (∀s w,w∈Ω→G s w∈Ω ∧ J (G s w)=H.flow.eval (orientedStationaryTime up s) (J w)):=by
  intro I K d Ω G J op
  let e:=orientedStationaryTime up
  have inv(s:ℝ)(y:X):P (-s) (P s y)=y:=by rw [←pg,neg_add_cancel,pz]
  have rev(s:ℝ)(y:X):P s (P (-s) y)=y:=by rw [←pg,add_neg_cancel,pz]
  have reach(s:ℝ)(y:X):d s (P s y)=B s y:=congrArg (B s) (inv s y)
  have law(s t:ℝ)(y:X):d (s+t) (P s y)=affinePairComposition (d s (P s y)) (d t y):=by
    have cancel:P (-(s+t)) (P s y)=P (-t) y:=by rw [←pg,show -(s+t)+s=(-t) by ring]
    change B (s+t) (P (-(s+t)) (P s y))=affinePairComposition _ _
    rw [cancel,reach,bg,rev]
  have dc:Continuous (fun z:ℝ×X=>d z.1 z.2):=bs.continuous.comp (continuous_fst.prodMk (ps.continuous.comp (continuous_fst.neg.prodMk continuous_snd)))
  have base(y:X):d 0 y=(0,1):=by change B 0 _=_;exact bz _
  obtain ⟨maps,za,ga,_,_⟩:=measured_all_time_affine_cocycle_acts_continuously_on_the_entire_swept_stationary_sheet P ps.continuous pz pg d dc (fun s y=>(read s _).2.1) base law
  have dom(w:ℝ×X)(hw:w∈Ω):w.1∈H.originalCenteredAffineDomain (L w.2):=by
    obtain ⟨s,h⟩:=hw
    have inD:((d s w.2).1)∈H.originalCenteredAffineDomain (L (P s (P (-s) w.2))):=(read s (P (-s) w.2)).1
    rwa [rev,h] at inD
  have action(s:ℝ)(w:ℝ×X)(hw:w∈Ω):J (G s w)=H.flow.eval (e s) (J w):=by
    have ph:=(genuine_affine_translation_of_the_original_maximal_parameter_domain H (L w.2) (L (P s w.2)) (e s) (B s w.2) (read s w.2)).2.2 w.1 (dom w hw)
    have eq:readLift (d s (P s w.2)) w.1=readLift (B s w.2) w.1:=congrArg (fun c=>readLift c w.1) (reach s w.2)
    change (H.originalCenteredAffinePhase (L (P s w.2)) (readLift (d s (P s w.2)) w.1)).1=_
    rw [eq];exact congrArg Prod.fst ph
  have atZero(y:X):((0:ℝ),y)∈Ω:=⟨0,congrArg Prod.fst (base y)⟩
  have init(y:X):ContMDiffAt K STModel ∞ J (0,y) ∧ Injective (mfderiv K STModel J (0,y)):=by
    let C:=chartAt (ℝ×ℝ) y; let l:=fun a:ℝ×ℝ=>L (C.symm a)
    let j:=fun w:ℝ×(ℝ×ℝ)=>(w.1,C.symm w.2)
    have yy:y∈C.source:=mem_chart_source (ℝ×ℝ) y
    have eq:C.symm (C y)=y:=C.left_inv yy
    have back:ContinuousAt C.symm (C y):=C.symm.continuousOn.continuousAt (C.open_target.mem_nhds (C.map_source yy))
    have orig:Tendsto j (𝓝 (0,C y)) (𝓝 (0,y)):=by
      have cs:Tendsto (fun v:ℝ×(ℝ×ℝ)=>v.2) (𝓝 ((0:ℝ),C y)) (𝓝 (C y)):=continuousAt_snd
      have ct:ContinuousAt (fun v:ℝ×(ℝ×ℝ)=>C.symm v.2) ((0:ℝ),C y):=back.tendsto.comp cs
      have cc:ContinuousAt j (0,C y):=continuousAt_fst.prodMk ct
      have xx:j (0,C y)=(0,y):=Prod.ext rfl eq
      exact xx ▸ cc.tendsto
    have att:∀ᶠ w:ℝ×(ℝ×ℝ) in 𝓝 (0,C y),w.1∈H.originalCenteredAffineDomain (l w.2):=
      (orig.eventually (op.mem_nhds (atZero y))).mono (fun _ h=>dom _ h)
    have picked:=seed y
    have zero:C y=0:=picked.1
    obtain ⟨loc,gram,go⟩:=the_real_angular_chart_transports_material_central_rank_and_original_positive_screen_to_and_from_its_written_coordinates y (fun x=>(L x).1) J H.g qs (pos y)
    obtain ⟨smooth,rank⟩:=strict_positivity_of_the_original_section_metric_and_the_actual_nonzero_light_tangent_give_full_material_rank_at_the_zero_affine_cut H (L y).1 l (C y) (zero.symm ▸ picked.2.2) (zero.symm ▸ picked.2.1) att loc gram (null _).1 (null _).2
    exact go smooth rank
  have smoothG(s:ℝ):ContMDiff K K ∞ (G s):=by
    have recB:ContMDiff K (RModel.prod RModel) ∞ (fun z:ℝ×X=>B s z.2):=bs.comp (contMDiff_const.prodMk contMDiff_snd)
    have lab:ContMDiff K I ∞ (fun z:ℝ×X=>P s z.2):=ps.comp (contMDiff_const.prodMk contMDiff_snd)
    have pos'(w:ℝ×X):(B s w.2).2≠0:=(read s w.2).2.1.ne'
    have div:ContMDiff K RModel ∞ (fun z:ℝ×X=>z.1/(B s z.2).2+(B s z.2).1):=(contMDiff_fst.div₀ recB.snd pos').add recB.fst
    apply (div.prodMk lab).congr
    intro z; exact Prod.ext (congrArg (fun c=>readLift c z.1) (reach s z.2)) rfl
  let A:=fun (s:ℝ)=>H.flow.eval (e s)
  have gs(s:ℝ):LeftInverse (G (-s)) (G s):=by
    intro w
    change G (-s) (G s w)=w
    exact (ga (-s) s w).symm.trans (by simpa only [neg_add_cancel] using za w)
  have ag(s:ℝ):LeftInverse (A (-s)) (A s):=by
    intro m;change H.flow.eval (e (-s)) (H.flow.eval (e s) m)=m
    have es:e (-s)= -(e s):=by cases up <;> simp [e,orientedStationaryTime]
    rw [←H.flow.add,es,neg_add_cancel,H.flow.zero]
  have full(w:ℝ×X)(hw:w∈Ω):∃s z,z∈{u:ℝ×X|u.1=0} ∧ G s z=w:=by
    obtain ⟨s,atS⟩:=hw
    refine ⟨s,(0,P (-s) w.2),rfl,Prod.ext ?_ (rev s _)⟩
    change readLift (d s (P s (P (-s) w.2))) 0=w.1
    rw [rev];simpa only [readLift,zero_div,zero_add] using atS
  have all:=every_attained_translate_of_the_zero_section_inherits_the_smoothness_and_injective_derivative_of_the_same_material_map_from_equivariance_on_the_open_reached_sheet Ω {u:ℝ×X|u.1=0} op G A J smoothG (fun s=>H.flow_smooth.comp (contMDiff_const.prodMk contMDiff_id)) gs ag maps action full
  refine ⟨all ?_,fun s w hw=>⟨maps s hw,action s w hw⟩⟩
  rintro ⟨r,y⟩ (hr:r=0);subst r;exact init y
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_positive_affine_reads_and_initial_physical_null_jet_turn_the_entire_reached_stationary_sheet_into_a_true_smooth_spacetime_immersion
