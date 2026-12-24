import C30RSeatEndsSmoothRadialInverse
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification
noncomputable section

/-- Two positive time readings with the same range on each original label
are smooth reparametrizations of one another. The new zero-time cut is thus
taken on the same complete sheet, even when its affine range is bounded
at one or both ends. No continuity of a chosen inverse is supplied. -/
theorem two_positive_smooth_readings_of_the_whole_same_affine_generator_on_every_native_angle_have_a_jointly_smooth_positive_change_of_time_which_preserves_the_original_label
 {A:Type}[NormedAddCommGroup A][NormedSpace ℝ A][CompleteSpace A]
 {X:Type*}[TopologicalSpace X][ChartedSpace A X][IsManifold 𝓘(ℝ,A) ∞ X]
 (K θ:ℝ×X→ℝ)(ks:ContMDiff (RModel.prod 𝓘(ℝ,A)) RModel ∞ K)
 (tsm:ContMDiff (RModel.prod 𝓘(ℝ,A)) RModel ∞ θ)
 (kd:∀t y,∃a>0,HasDerivAt (fun u:ℝ=>K (u,y)) a t)
 (td:∀t y,∃a>0,HasDerivAt (fun u:ℝ=>θ (u,y)) a t)
 (ran:∀y,range (fun t=>θ (t,y))=range (fun t=>K (t,y))):
 ∃R:ℝ×X→ℝ,ContMDiff (RModel.prod 𝓘(ℝ,A)) RModel ∞ R ∧
  (∀w,K (R w,w.2)=θ w) ∧ (∀y,Bijective (fun t=>R (t,y))) ∧
  ∀t y,∃a>0,HasDerivAt (fun u:ℝ=>R (u,y)) a t:=by
 classical
 have strict {f:ℝ→ℝ}(h:∀t,∃a>0,HasDerivAt f a t):StrictMono f:=by
   apply strictMono_of_deriv_pos;intro t
   obtain ⟨a,ap,dr⟩:=h t;exact dr.deriv.symm ▸ ap
 have km(y:X):StrictMono (fun u:ℝ=>K (u,y)):=strict fun t=>kd t y
 have tm(y:X):StrictMono (fun u:ℝ=>θ (u,y)):=strict fun t=>td t y
 have filled(w:ℝ×X):∃a,K (a,w.2)=θ w:=by
   have hh:θ w∈range (fun t=>θ (t,w.2)):=⟨w.1,rfl⟩
   rwa [ran] at hh
 choose R rt using filled
 have bij(y:X):Bijective (fun t=>R (t,y)):=by
  constructor
  · intro a b eq
    apply (tm y).injective
    exact (rt (a,y)).symm.trans ((congrArg (fun x=>K (x,y)) eq).trans (rt (b,y)))
  · intro s
    have hh:K (s,y)∈range (fun t=>K (t,y)):=⟨s,rfl⟩
    rw [←ran] at hh
    obtain ⟨t,read⟩:=hh
    exact ⟨t,(km y).injective ((rt (t,y)).trans read)⟩
 have rc:Continuous R:=by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_order.mpr
  constructor
  · intro a h
    have c:Continuous (fun w:ℝ×X=>K (a,w.2)):=ks.continuous.comp (continuous_const.prodMk continuous_snd)
    have below:K (a,z.2)<θ z:=(km z.2 h).trans_eq (rt z)
    filter_upwards [c.continuousAt.eventually_lt tsm.continuous.continuousAt below] with w hw
    apply (km w.2).lt_iff_lt.mp
    exact hw.trans_eq (rt w).symm
  · intro a h
    have c:Continuous (fun w:ℝ×X=>K (a,w.2)):=ks.continuous.comp (continuous_const.prodMk continuous_snd)
    have above:θ z<K (a,z.2):=(rt z).symm.trans_lt (km z.2 h)
    filter_upwards [tsm.continuous.continuousAt.eventually_lt c.continuousAt above] with w hw
    apply (km w.2).lt_iff_lt.mp
    exact (rt w).trans_lt hw
 have rs:ContMDiff (RModel.prod 𝓘(ℝ,A)) RModel ∞ R:=by
   rintro w
   let I:=𝓘(ℝ,A);let J:=RModel.prod I
   let V:=ℝ×A;let e:=chartAt A w.2
   let f:=fun p:ℝ×X=>(p.1,e p.2)
   let j:=fun p:V=>(p.1,e.symm p.2)
   let y₀:=f w
   have cen:w.2∈e.source:=mem_chart_source A w.2
   have cap:y₀.2∈e.target:=e.map_source cen
   have jr:j y₀=w:=Prod.ext rfl (e.left_inv cen)
   have ey:e.symm y₀.2=w.2:=e.left_inv cen
   have main:ContMDiffAt J 𝓘(ℝ,V) ∞ f w:=by
     have ec:ContMDiffAt I I ∞ e w.2:=(contMDiffOn_chart (I:=I) (x:=w.2) w.2 cen).contMDiffAt (e.open_source.mem_nhds cen)
     exact (contMDiffAt_prod_module_iff _).mpr ⟨contMDiffAt_fst,ec.comp w contMDiffAt_snd⟩
   have ax:ContMDiffAt 𝓘(ℝ,V) I ∞ (fun p:V=>e.symm p.2) y₀:=by
     have rev:ContMDiffAt I I ∞ e.symm y₀.2:=(contMDiffOn_chart_symm (I:=I) (x:=w.2) y₀.2 cap).contMDiffAt (e.open_target.mem_nhds cap)
     have pr:ContMDiffAt 𝓘(ℝ,V) I ∞ Prod.snd y₀:=contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
     exact rev.comp y₀ pr
   let a:=fun p:V=>R (j p)
   let d:=fun p:V×ℝ=>K (p.2,e.symm p.1.2)-θ (j p.1)
   have ac:ContinuousAt a y₀:=rc.continuousAt.comp (continuousAt_fst.prodMk ax.continuousAt)
   have root:∀ᶠ z in 𝓝 y₀,d (z,a z)=0:=Eventually.of_forall (fun z=>sub_eq_zero.mpr (rt (j z)))
   let q:V×ℝ:=(y₀,a y₀);let D:=𝓘(ℝ,V×ℝ)
   have f₀:ContMDiffAt D 𝓘(ℝ,V) ∞ Prod.fst q:=contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
   have f₁:ContMDiffAt D RModel ∞ Prod.snd q:=contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
   have xr:ContMDiffAt D I ∞ (fun p:V×ℝ=>e.symm p.1.2) q:=ax.comp (f:=Prod.fst) q f₀
   have oldt:ContMDiffAt D RModel ∞ (fun p:V×ℝ=>p.1.1) q:=contMDiffAt_iff_contDiffAt.mpr (contDiffAt_fst.comp q contDiffAt_fst)
   have ts:ContMDiffAt D RModel ∞ (fun p:V×ℝ=>θ (j p.1)) q:=(tsm _).comp q (oldt.prodMk xr)
   have u₀:ContMDiffAt J RModel ∞ K (q.2,e.symm q.1.2):=ks _
   have dr:ContDiffAt ℝ ∞ d q:=contMDiffAt_iff_contDiffAt.mp ((u₀.comp q (f₁.prodMk xr)).sub ts)
   obtain ⟨v,vp,s⟩:=kd (a y₀) (e.symm y₀.2)
   have h₁:HasDerivAt (fun z:ℝ=>d (y₀,z)) v q.2:=s.sub_const (θ (j y₀))
   have path:HasDerivAt (fun z:ℝ=>(y₀,z)) (0,1) q.2:=(hasDerivAt_const _ y₀).prodMk (hasDerivAt_id _)
   have h₂:HasDerivAt (fun z:ℝ=>d (y₀,z)) (fderiv ℝ d q (0,1)) q.2:=(dr.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt q.2 path
   have non:fderiv ℝ d q (0,1)≠0:=by rw [h₂.unique h₁];exact vp.ne'
   have h:=WedgeEdge.original_wedge_selected_edge_is_smooth_of_actual_gap d y₀ a dr ac root non
   apply ((contMDiffAt_iff_contDiffAt.mpr h).comp w main).congr_of_eventuallyEq
   have st:∀ᶠ p:ℝ×X in 𝓝 w,p.2∈e.source:=continuous_snd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds cen)
   filter_upwards [st] with p hp
   change R p=R (p.1,e.symm (e p.2))
   rw [e.left_inv hp]
 refine ⟨R,rs,rt,bij,?_⟩
 intro t y
 let f:=fun u:ℝ=>R (u,y)
 have ff:ContMDiff RModel RModel ∞ f:=rs.comp (contMDiff_id.prodMk contMDiff_const)
 have df:HasDerivAt f (deriv f t) t:=((contMDiff_iff_contDiff.mp ff).differentiable (by decide) t).hasDerivAt
 obtain ⟨v,vp,old⟩:=kd (f t) y
 obtain ⟨u,up,new⟩:=td t y
 have comp:(fun s:ℝ=>K (s,y))∘f=fun s:ℝ=>θ (s,y):=funext fun s=>rt (s,y)
 have h:=old.comp t df
 rw [comp] at h
 have eq:v*deriv f t=u:=h.unique new
 refine ⟨deriv f t,?_,df⟩
 by_contra! h
 exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos vp.le h)) (eq.symm ▸ up)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.two_positive_smooth_readings_of_the_whole_same_affine_generator_on_every_native_angle_have_a_jointly_smooth_positive_change_of_time_which_preserves_the_original_label
