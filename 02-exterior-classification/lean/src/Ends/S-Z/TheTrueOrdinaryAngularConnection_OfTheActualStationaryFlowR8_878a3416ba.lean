import C30RSeatEndsTheLocalCovariantLawOfTheRealStationaryAffineReadPropagatesAroundItsWholeAngularOrbitWithoutAssumingTheOrdinaryBandCompactOrOneSpacetimeChartCoversThePeriodR3
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.LocallyConstant.Basic

open Set Function Filter Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
variable {A X:Type*}[NormedAddCommGroup A][NormedSpace ℝ A][TopologicalSpace X][ChartedSpace A X]
 [IsManifold 𝓘(ℝ,A) ∞ X]

private theorem md_at_all_of_original_flow_neighborhoods
 (P:ℝ→X→X)(pc:Continuous (fun w:ℝ×X=>P w.1 w.2))(grp:∀s t x,P (s+t) x=P s (P t x))
 (seed:∀x:X,∀ᶠ w:ℝ×X in 𝓝 ((0:ℝ),x),MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,A) (P w.1) w.2):
 ∀s,MDifferentiable 𝓘(ℝ,A) 𝓘(ℝ,A) (P s):=by
  let I:=𝓘(ℝ,A)
  have step(s t:ℝ)(x:X)(a:MDifferentiableAt I I (P s) (P t x))(b:MDifferentiableAt I I (P t) x):
      MDifferentiableAt I I (P (s+t)) x:=by rw [show P (s+t)=P s∘P t from funext (grp s t)];exact a.comp x b
  intro t x
  let times:Set ℝ:={s|MDifferentiableAt I I (P s) x}
  have near(s:ℝ):∀ᶠ u:ℝ in 𝓝 s,u∈times↔s∈times:=by
    have fw:Continuous (fun u:ℝ=>(u-s,P s x)):=(continuous_id.sub continuous_const).prodMk continuous_const
    have bw:Continuous (fun u:ℝ=>(s-u,P u x)):=(continuous_const.sub continuous_id).prodMk (pc.comp (continuous_id.prodMk continuous_const))
    have a:Tendsto (fun u:ℝ=>(u-s,P s x)) (𝓝 s) (𝓝 ((0:ℝ),P s x)):=by simpa only [sub_self] using fw.tendsto s
    have b:Tendsto (fun u:ℝ=>(s-u,P u x)) (𝓝 s) (𝓝 ((0:ℝ),P s x)):=by simpa only [sub_self] using bw.tendsto s
    filter_upwards [a.eventually (seed (P s x)),b.eventually (seed (P s x))] with u plus minus
    exact ⟨fun yes=>sub_add_cancel s u ▸ step (s-u) u x minus yes,fun yes=>sub_add_cancel u s ▸ step (u-s) s x plus yes⟩
  have op:IsOpen times:=isOpen_iff_mem_nhds.mpr fun s hs=>(near s).mono (fun _ w=>w.mpr hs)
  have neg:IsOpen timesᶜ:=isOpen_iff_mem_nhds.mpr fun s hs=>(near s).mono (fun _ w h=>hs (w.mp h))
  have all:times=univ:=(show IsClopen times from ⟨isOpen_compl_iff.mp neg,op⟩).eq_univ ⟨0,(seed x).self_of_nhds⟩
  change t∈times;rw [all];exact mem_univ t

/-- The same physical receipt and the genuine angular differential can be
read in one centred screen at a time. The source/recipient need not lie in
one such screen for all real times. Zero derivative at the return gives
ordinary local constancy, by using an actual open ball in each chart, not
connectedness of a possibly disconnected ordinary sign band. -/
theorem the_original_local_angular_connection_law_on_the_actual_screen_cover_makes_the_oriented_scalar_affine_gain_locally_constant_on_the_whole_pointwise_returning_band
 (P:ℝ→X→X)(B:ℝ→X→ℝ×ℝ)(w:X→A→L[ℝ]ℝ)(e:X→OpenPartialHomeomorph X A)(charts:∀i,chartAt A i=e i)
 (η:X→A→A→L[ℝ]ℝ)(pc:Continuous (fun z:ℝ×X=>P z.1 z.2))(idP:∀x,P 0 x=x)
 (grp:∀s t x,P (s+t) x=P s (P t x))(bp:∀s x,0<(B s x).2)
 (law:∀s t x,B (s+t) (P s x)=(readLift (B s (P s x)) (B t x).1,(B s (P s x)).2*(B t x).2)):
 let I:=𝓘(ℝ,A);let F:=fun s x=>Real.log ((B s (P s x)).2)⁻¹
 let R:=fun (i:X)(s:ℝ)=>e i∘(P s∘(e i).symm)
 (∀i:X,∀ᶠ y:A in 𝓝 (e i i),η i y=(w ((e i).symm y)).comp (mfderiv I I (e i).symm y) ∧
      w ((e i).symm y)=(η i y).comp (mfderiv I I (e i) ((e i).symm y)))→
 (∀i:X,∀ᶠ z:ℝ×A in 𝓝 ((0:ℝ),e i i),DifferentiableAt ℝ (R i z.1) z.2 ∧
      HasFDerivAt ((F z.1)∘(e i).symm) (η i z.2-(η i (R i z.1 z.2)).comp (fderiv ℝ (R i z.1) z.2)) z.2)→
 (∀s x,HasMFDerivAt I RModel (F s) x (w x-(w (P s x)).comp (show A→L[ℝ]A from mfderiv I I (P s) x))) ∧
 ∀T:ℝ,(∀x,P T x=x)→IsLocallyConstant (fun x:X=>(B T x).2⁻¹):=by
  intro I F R written seed
  have src(i:X):i∈(e i).source:=(charts i) ▸ mem_chart_source _ _
  have fd(i x:X)(h:x∈(e i).source):MDifferentiableAt I I (e i) x:=by
    rw [←charts i] at h ⊢;exact ((contMDiffOn_chart (I:=I) (n:=∞) (x:=i)).contMDiffAt ((chartAt _ i).open_source.mem_nhds h)).mdifferentiableAt (by simp)
  have bd(i:X)(y:A)(h:y∈(e i).target):MDifferentiableAt I I (e i).symm y:=by
    rw [←charts i] at h ⊢;exact ((contMDiffOn_chart_symm (I:=I) (n:=∞) (x:=i)).contMDiffAt ((chartAt _ i).open_target.mem_nhds h)).mdifferentiableAt (by simp)
  let C:=fun (s:ℝ)(x:X)=>HasMFDerivAt I RModel (F s) x (w x-(w (P s x)).comp (show A→L[ℝ]A from mfderiv I I (P s) x))
  have localData(i:X):∀ᶠ z:ℝ×X in 𝓝 ((0:ℝ),i),MDifferentiableAt I I (P z.1) z.2 ∧ C z.1 z.2:=by
    let i₀:=((0:ℝ),i)
    have st:Tendsto (Prod.snd:ℝ×X→X) (𝓝 i₀) (𝓝 i):=continuous_snd.tendsto i₀
    have pt:Tendsto (fun z:ℝ×X=>P z.1 z.2) (𝓝 i₀) (𝓝 i):=idP i ▸ pc.tendsto i₀
    have et:Tendsto (e i) (𝓝 i) (𝓝 (e i i)):=((e i).continuousAt (src i)).tendsto
    have yt:=et.comp st;have yr:=et.comp pt
    have tick:Tendsto (fun z:ℝ×X=>(z.1,e i z.2)) (𝓝 i₀) (𝓝 ((0:ℝ),e i i)):=(continuous_fst.tendsto i₀).prodMk_nhds yt
    filter_upwards [tick.eventually (seed i),yt.eventually (written i),yr.eventually (written i),
      st.eventually ((e i).open_source.mem_nhds (src i)),pt.eventually ((e i).open_source.mem_nhds (src i))] with z raw srcRow dstRow xs ds
    let x:=z.2;let t:=z.1;let y:=e i x;let a:=P t x
    have atx:(e i).symm y=x:=(e i).left_inv xs
    have ata:(e i).symm (e i a)=a:=(e i).left_inv ds
    have atR:R i t y=e i a:=by change e i (P t ((e i).symm y))=e i a;rw [atx]
    have D:=fd i x xs
    have J:MDifferentiableAt I I (R i t) y:=mdifferentiableAt_iff_differentiableAt.mpr raw.1
    have E₁:MDifferentiableAt I I (e i).symm (R i t y):=atR.symm ▸ bd i _ ((e i).map_source ds)
    let lift:=((e i).symm)∘((R i t)∘(e i))
    have Pcont:Continuous (P t):=pc.comp (continuous_const.prodMk continuous_id)
    have eq:P t=ᶠ[𝓝 x]lift:=by
      filter_upwards [(e i).open_source.mem_nhds xs,Pcont.continuousAt.eventually ((e i).open_source.mem_nhds ds)] with u hu vu
      change P t u=(e i).symm (e i (P t ((e i).symm (e i u))))
      rw [(e i).left_inv hu,(e i).left_inv vu]
    have deriv:HasMFDerivAt I I (P t) x ((mfderiv I I (e i).symm (R i t y)).comp
        ((mfderiv I I (R i t) y).comp (mfderiv I I (e i) x))):=
       (E₁.hasMFDerivAt.comp x (J.hasMFDerivAt.comp x D.hasMFDerivAt)).congr_of_eventuallyEq_abuse eq
    have feq:F t=ᶠ[𝓝 x](((F t)∘(e i).symm)∘(e i)):=by
      filter_upwards [(e i).open_source.mem_nhds xs] with u hu;exact congrArg (F t) ((e i).left_inv hu).symm
    have fjet:HasMFDerivAt I RModel (F t) x ((η i y-(η i (R i t y)).comp (fderiv ℝ (R i t) y)).comp (mfderiv I I (e i) x)):=
      (raw.2.hasMFDerivAt.comp x D.hasMFDerivAt).congr_of_eventuallyEq_abuse feq
    refine ⟨deriv.mdifferentiableAt,?_⟩
    change HasMFDerivAt I RModel (F t) x _
    have readFrom:w x=(η i y).comp (mfderiv I I (e i) x) :=by
      have r:w ((e i).symm y)=(η i y).comp (mfderiv I I (e i) ((e i).symm y)):=srcRow.2
      rwa [atx] at r
    have readTo:η i (R i t y)=(w a).comp (mfderiv I I (e i).symm (R i t y)) :=by
      have r:η i (e i a)=(w ((e i).symm (e i a))).comp (mfderiv I I (e i).symm (e i a)):=dstRow.1
      rw [ata] at r
      rwa [atR]
    have rowEq : w x - (w (P t x)).comp (show A→L[ℝ]A from mfderiv I I (P t) x) =
        (η i y-(η i (R i t y)).comp (fderiv ℝ (R i t) y)).comp (mfderiv I I (e i) x) := by
      rw [deriv.mfderiv,readFrom,readTo,mfderiv_eq_fderiv (f:=R i t)]
      apply ContinuousLinearMap.ext; intro v; rfl
    rw [rowEq];exact fjet
  have all:=the_same_affine_gain_cocycle_propagates_its_native_local_covariant_differential_at_every_real_stationary_time_and_has_zero_first_jet_at_every_open_pointwise_return
     P B w pc (md_at_all_of_original_flow_neighborhoods P pc grp (fun i=>(localData i).mono (fun _ h=>h.1)))
     idP grp bp law (fun i=>(localData i).mono (fun _ h=>h.2))
  refine ⟨all.1,?_⟩
  intro T fixed
  have vanish(x:X):HasMFDerivAt I RModel (F T) x 0:=all.2 T univ isOpen_univ (fun z _=>fixed z) x (mem_univ x)
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  let c:=e x;let y₀:=c x
  obtain ⟨r,rp,inc⟩:=Metric.mem_nhds_iff.mp (c.open_target.mem_nhds (c.map_source (src x)))
  let D:=Metric.ball y₀ r;let G:=(F T)∘c.symm
  have jet(y:A)(hy:y∈D):HasFDerivAt G (0 : A →L[ℝ] ℝ) y:=by
    have back:=bd x y (inc hy)
    have j:HasMFDerivAt I RModel G y ((0:A→L[ℝ]ℝ).comp (mfderiv I I c.symm y)):=(vanish (c.symm y)).comp y back.hasMFDerivAt
    have sm : DifferentiableAt ℝ G y := mdifferentiableAt_iff_differentiableAt.mp j.mdifferentiableAt
    have zero : fderiv ℝ G y = (0 : A →L[ℝ] ℝ) := by
      apply ContinuousLinearMap.ext; intro v
      change (fderiv ℝ G y v : ℝ) = (0:ℝ)
      have fv : (fderiv ℝ G y v : ℝ) = (mfderiv I RModel G y v : ℝ) := (congrArg (fun T : A →L[ℝ] ℝ => T v) (mfderiv_eq_fderiv (f:=G) (x:=y))).symm
      have jm : (mfderiv I RModel G y v : ℝ) = (0:ℝ) := congrArg (fun T : A →L[ℝ] ℝ => T v) j.mfderiv
      exact fv.trans jm
    exact zero ▸ sm.hasFDerivAt
  have flat(y:A)(hy:y∈D):G y=G y₀:=by
    apply (convex_ball y₀ r).is_const_of_fderivWithin_eq_zero (fun z hz=>(jet z hz).differentiableAt.differentiableWithinAt) _ hy (Metric.mem_ball_self rp)
    intro z hz;rw [fderivWithin_of_isOpen Metric.isOpen_ball hz,(jet z hz).fderiv]
  filter_upwards [(c.continuousAt (src x)).eventually (Metric.ball_mem_nhds y₀ rp),c.open_source.mem_nhds (src x)] with u hu source
  have l:=flat (c u) hu
  change Real.log ((B T (P T (c.symm (c u)))).2)⁻¹=Real.log ((B T (P T (c.symm (c x)))).2)⁻¹ at l
  rw [c.left_inv source,c.left_inv (src x),fixed u,fixed x] at l
  simpa only [Real.exp_log (inv_pos.mpr (bp T u)),Real.exp_log (inv_pos.mpr (bp T x))] using congrArg Real.exp l

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_local_angular_connection_law_on_the_actual_screen_cover_makes_the_oriented_scalar_affine_gain_locally_constant_on_the_whole_pointwise_returning_band