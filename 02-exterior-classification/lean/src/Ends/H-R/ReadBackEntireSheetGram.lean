import C30RSeatEndsEntireScreenPullback
import C30RSeatEndsOriginalCentralScreen
import C30RSeatEndsEquivariantMaterialGeometry
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
/-- The two-by-two screen on an actual marked section is the full pullback
on its entire genuine material sheet; the kernel line is its true radial
coordinate. No prior Gaussian null chart or complete end collar is input. -/
theorem the_full_material_spacetime_metric_of_one_true_positive_affine_angular_cocycle_is_its_original_screen_pulled_back_by_the_true_material_projection
    {X:Type*}[TopologicalSpace X][ChartedSpace (ℝ×ℝ) X][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ X]
    (H:ClassificationInput (M:=M) (S:=S))(up:Bool)(P:ℝ→X→X)(B:ℝ→X→ℝ×ℝ)(L:X→M×SpaceTimeModel)
    (pz:∀x,P 0 x=x)(pg:∀s t x,P (s+t) x=P s (P t x))
    (ps:ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) 𝓘(ℝ,ℝ×ℝ) ∞ (fun w:ℝ×X=>P w.1 w.2))
    (bs:ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) (RModel.prod RModel) ∞ (fun w:ℝ×X=>B w.1 w.2))
    (bz:∀x,B 0 x=(0,1))(bg:∀s t x,B (s+t) x=affinePairComposition (B s (P t x)) (B t x))
    (read:∀s x,ActualAffineRead H (L (P s x)) (H.stationaryPhase (orientedStationaryTime up s) (L x)) (B s x)):
    let I:=𝓘(ℝ,ℝ×ℝ);let K:=RModel.prod I;let q:=fun y:X=>(L y).1;let γ:=H.actualOrdinarySectionForm q
    let d:=fun s x=>B s (P (-s) x);let Ω:=SweptAffineSet d;let G:=sweptAffineMovement P d
    let J:=fun w:ℝ×X=>(H.originalCenteredAffinePhase (L w.2) w.1).1
    IsOpen Ω→(∀w∈Ω,ContMDiffAt K STModel ∞ J w)→
    (∀s w,w∈Ω→G s w∈Ω ∧ J (G s w)=H.flow.eval (orientedStationaryTime up s) (J w))→
    (∀s x (u v:TangentSpace I x),γ (P s x) (mfderiv I I (P s) x u) (mfderiv I I (P s) x v)=γ x u v)→
    (∀x,H.g (q x) (L x).2 (L x).2=0 ∧ (∀v:TangentSpace I x,H.g (q x) (L x).2 (mfderiv I STModel q x v)=0))→
    ∀w∈Ω,∀v u:ℝ×(ℝ×ℝ),H.g (J w) (mfderiv K STModel J w v) (mfderiv K STModel J w u)=γ w.2 v.2 u.2:=by
  intro I K q γ d Ω G J op js action isom radical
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
  have smoothG(s:ℝ):ContMDiff K K ∞ (G s):=by
    have recB:ContMDiff K (RModel.prod RModel) ∞ (fun z:ℝ×X=>B s z.2):=bs.comp (contMDiff_const.prodMk contMDiff_snd)
    have lab:ContMDiff K I ∞ (fun z:ℝ×X=>P s z.2):=ps.comp (contMDiff_const.prodMk contMDiff_snd)
    have pos'(w:ℝ×X):(B s w.2).2≠0:=(read s w.2).2.1.ne'
    have div:ContMDiff K RModel ∞ (fun z:ℝ×X=>z.1/(B s z.2).2+(B s z.2).1):=(contMDiff_fst.div₀ recB.snd pos').add recB.fst
    apply (div.prodMk lab).congr
    intro z; exact Prod.ext (congrArg (fun c=>readLift c z.1) (reach s z.2)) rfl
  have gs(s:ℝ):LeftInverse (G (-s)) (G s):=by
    intro w
    change G (-s) (G s w)=w
    exact (ga (-s) s w).symm.trans (by simpa only [neg_add_cancel] using za w)
  have full(w:ℝ×X)(hw:w∈Ω):∃s z,z∈{u:ℝ×X|u.1=0} ∧ G s z=w:=by
    obtain ⟨s,atS⟩:=hw
    refine ⟨s,(0,P (-s) w.2),rfl,Prod.ext ?_ (rev s _)⟩
    change readLift (d s (P s (P (-s) w.2))) 0=w.1
    rw [rev];simpa only [readLift,zero_div,zero_add] using atS
  have back(w:ℝ×X)(hw:w∈Ω):∃s,(G s w).1=0:=by
    obtain ⟨s,z,z0,zw⟩:=full w hw
    refine ⟨-s,?_⟩
    change z.1=0 at z0
    rw [←zw,gs s z];exact z0
  have ss(s:ℝ):ContMDiff I I ∞ (P s):=ps.comp (contMDiff_const.prodMk contMDiff_id)
  have all:=the_same_material_spacetime_immersion_has_its_initial_physical_screen_metric_at_all_reached_times_from_the_actual_Killing_and_angular_isometries H (orientedStationaryTime up) P G J γ Ω op smoothG ss js action (fun _ _=>rfl) back isom
  have centr(z:ℝ×X)(hz:z∈Ω)(zero:z.1=0)(v u:TangentSpace K z):
      H.g (J z) (mfderiv K STModel J z v) (mfderiv K STModel J z u) =
        γ z.2 (mfderiv K I (Prod.snd:ℝ×X→X) z v) (mfderiv K I (Prod.snd:ℝ×X→X) z u):=by
    rcases z with ⟨r,y⟩
    change r=0 at zero;subst r
    have eq:=the_true_radial_and_section_derivatives_split_the_entire_central_material_metric_into_its_original_rank_two_screen H L y (js _ hz) (radical y).1 (radical y).2
    rw [mfderiv_snd]
    exact eq.2 v u
  intro w hw v u
  have snd_read(a:ℝ×(ℝ×ℝ)):mfderiv K I (Prod.snd:ℝ×X→X) w a=a.2:=by
    rw [mfderiv_snd];rfl
  calc
    _ = γ w.2 (mfderiv K I (Prod.snd:ℝ×X→X) w v) (mfderiv K I (Prod.snd:ℝ×X→X) w u) := all centr w hw v u
    _ = _ := by rw [snd_read,snd_read]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_full_material_spacetime_metric_of_one_true_positive_affine_angular_cocycle_is_its_original_screen_pulled_back_by_the_true_material_projection
