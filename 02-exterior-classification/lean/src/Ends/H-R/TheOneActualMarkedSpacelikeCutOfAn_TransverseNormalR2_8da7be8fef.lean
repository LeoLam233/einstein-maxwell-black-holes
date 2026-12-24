import C30RSeatEndsTheTruePhysicalMetricOnAnEntireReachedOrdinaryHalfSheetIsInvariantUnderArbitrarySmoothRecutsInItsActualNullClockWithoutCompactnessOfTheAngularRoomR3
import C30RSeatEndsTransverseEquivariance
import C30RSeatEndsSingleSheetInducedMetric

open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]

/-- No compactness of this ordinary piece. Sliding the entire genuine
log-clock sheet, including its time direction, to its ORIGINAL spacelike
marked cut determines the whole metric. Consequently the outward null
normal belongs to these very clock cuts and is carried by the original
four-dimensional stationary flow. -/
theorem a_smooth_reached_ordinary_clock_sheet_in_the_true_horizon_with_its_original_cut_owns_all_its_original_metric_rows_and_one_unique_outward_transverse_null_on_every_time_level
    (H:ClassificationInput (M:=M) (S:=S))(q:C→M)(h:C→ℝ)
    (V:ℝ×C→M)(P:ℝ→C→C)
    (hs:ContMDiff 𝓘(ℝ,ℝ×ℝ) RModel ∞ h)(qs:ContMDiff 𝓘(ℝ,ℝ×ℝ) STModel ∞ q)
    (old:∀y:C,V (h y,y)=q y)(trueH:∀w,V w∈H.Hplus)
    (pz:∀x,P 0 x=x)(pg:∀s t y,P (s+t) y=P s (P t y))
    (ps:∀s,ContMDiff 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,ℝ×ℝ) ∞ (P s)):
    let I:=𝓘(ℝ,ℝ×ℝ);let A:=RModel.prod I;let D:=fun w=>mfderiv A STModel V w
    let γ:=H.actualOrdinarySectionForm q
    ContMDiff A STModel ∞ V→(∀s v,V (v.1+s,P s v.2)=H.flow.eval s (V v))→
    (∀y w,w≠0→0<γ y w w)→
    (∀v,H.g (V v) (D v (1,0)) (D v (1,0))=0 ∧ H.g (V v) (D v (1,0)) (H.timeDirection (V v))<0)→
    (∀v,∀l r:ℝ×(ℝ×ℝ),H.g (V v) (D v l) (D v r)=γ v.2 l.2 r.2) ∧
    ∃N:(w:ℝ×C)→TVec (V w),
       (∀w,H.g (V w) (D w (1,0)) (N w)=1 ∧ (∀a:ℝ×ℝ,H.g (V w) (D w (0,a)) (N w)=0) ∧
           H.g (V w) (N w) (N w)=0 ∧ 0<H.g (V w) (N w) (H.timeDirection (V w)) ∧
           ∀n:TVec (V w),H.g (V w) (D w (1,0)) n=1→(∀v:ℝ×ℝ,H.g (V w) (D w (0,v)) n=0)→H.g (V w) n n=0→n=N w) ∧
       ∀s w,H.stationaryPhase s (V w,N w)=(V (w.1+s,P s w.2),N (w.1+s,P s w.2)):=by
  classical
  intro I A D γ vs equiv positive time
  have leg(t:ℝ)(x:C):MDifferentiableAt RModel STModel (fun s:ℝ=>V (s,x)) t ∧
       H.g (V (t,x)) (velocity (fun s:ℝ=>V (s,x)) t) (velocity (fun s:ℝ=>V (s,x)) t)=0:=by
    let e:=fun s:ℝ=>(s,x)
    have de:MDifferentiableAt RModel A e t:=mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have sd:mfderiv RModel A e t (1:ℝ)=(1,0):=by
      change mfderiv RModel A (fun s:ℝ=>(id s,(fun _:ℝ=>x) s)) t (1:ℝ)=_
      rw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const,mfderiv_id,mfderiv_const];rfl
    have v:=mfderiv_comp_apply t (vs.mdifferentiable (by decide) (t,x)) de (1:ℝ)
    change velocity (fun s:ℝ=>V (s,x)) t=D (t,x) (mfderiv RModel A e t (1:ℝ)) at v
    rw [sd] at v
    exact ⟨(vs.mdifferentiable (by decide) (t,x)).comp t de,by rw [v];exact (time (t,x)).1⟩
  let ck:=fun (s:ℝ)(w:ℝ×C)=>s*w.1+(1-s)*h w.2
  let f:=fun (s:ℝ)(w:ℝ×C)=>V (ck s w,w.2)
  have continuousClock:Continuous (fun z:ℝ×(ℝ×C)=>ck z.1 z.2):=
    (continuous_fst.mul (continuous_fst.comp continuous_snd)).add
      ((continuous_const.sub continuous_fst).mul (hs.continuous.comp (continuous_snd.comp continuous_snd)))
  have cds(s:ℝ):ContMDiff A RModel ∞ (ck s):=(contMDiff_const.mul contMDiff_fst).add (contMDiff_const.mul (hs.comp contMDiff_snd))
  have fs(s:ℝ):ContMDiff A STModel ∞ (f s):=vs.comp ((cds s).prodMk contMDiff_snd)
  have at1:f 1=V:=by funext x;change V (1*x.1+(1-1)*h x.2,x.2)=V x;simp
  have at0:f 0=q∘Prod.snd:=by funext x;change V (0*x.1+(1-0)*h x.2,x.2)=q x.2;simp [old]
  have all:=any_continuous_deformation_of_native_time_cuts_along_the_same_actual_null_clocks_leaves_their_full_physical_pullback_metric_unchanged A H V vs.continuous trueH leg Prod.snd continuous_snd ck continuousClock (fun s y=>(fs s).mdifferentiable (by decide) y)
  have metric(v:ℝ×C)(l r:ℝ×(ℝ×ℝ)):H.g (V v) (D v l) (D v r)=γ v.2 l.2 r.2:=by
    have value:=all 1 0 v l r
    change H.g (f 1 v) (mfderiv A STModel (f 1) v l) (mfderiv A STModel (f 1) v r)=H.g (f 0 v) (mfderiv A STModel (f 0) v l) (mfderiv A STModel (f 0) v r) at value
    rw [at1,at0,mfderiv_comp v (qs.mdifferentiable (by decide) v.2) mdifferentiableAt_snd,mfderiv_snd] at value
    exact value
  exact ⟨metric,genuine_stationary_spacetime_time_translation_and_angular_motion_transport_the_whole_unique_transverse_light_normal_of_the_true_clock_cuts H P V id γ pz pg ps vs equiv metric positive (fun w=>(time w).2)⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_smooth_reached_ordinary_clock_sheet_in_the_true_horizon_with_its_original_cut_owns_all_its_original_metric_rows_and_one_unique_outward_transverse_null_on_every_time_level
