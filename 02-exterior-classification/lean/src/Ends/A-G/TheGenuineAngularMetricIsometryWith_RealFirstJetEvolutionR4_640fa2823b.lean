import C30RSeatEndsTod6.C30RSeatEndsThePositivePhysicalAngularGramInItsOriginalTwoCoordinatesDeterminesItsOwnSmoothConnectionAndIntertwinesEveryActualLocalIsometryR5
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
set_option maxHeartbeats 0
local notation "Y" => ℝ×ℝ
local notation "B" => (Y→L[ℝ]Y→L[ℝ]ℝ)
local notation "J" => (Y×Y×Y×Y)
local notation "e₁" => nativeFirstAngularAxis
local notation "e₂" => nativeSecondAngularAxis

def nativeAngularTwoColumns (U V w:Y):Y:=w.1 • U+w.2 • V

/-- The prolonged equation is along a straight line in an ACTUAL angular
chart, with state (source position, target position, two physical columns).
It uses no geodesic completeness and makes no global linearity assumption
about the angular coordinates. -/
def nativeAngularFirstJetEquation (G:Y→B)(w:Y)(s:J):J:=
  let a:=s.1
  let x:=s.2.1
  let U:=s.2.2.1
  let V:=s.2.2.2
  let L:=nativeAngularTwoColumns U V
  let Γ:=nativeActualAngularConnection G
  (w,L w,L (Γ a w e₁)-Γ x (L w) U,L (Γ a w e₂)-Γ x (L w) V)

private theorem nativeAngularFirstJetEquation_regular (G:Y→B)(w:Y)(s:J)
    (gs:ContDiffAt ℝ ∞ G s.1)(gt:ContDiffAt ℝ ∞ G s.2.1)
    (ns:nativeAngularMatrixDet (G s.1)≠0)(nt:nativeAngularMatrixDet (G s.2.1)≠0):
    ContDiffAt ℝ 1 (nativeAngularFirstJetEquation G w) s:=by
  let v:=fun q:J=>nativeAngularTwoColumns q.2.2.1 q.2.2.2 w
  have vp:ContDiff ℝ ∞ v:=by dsimp [v,nativeAngularTwoColumns]; fun_prop
  have one(i:Y):ContDiffAt ℝ ∞ (fun q:J=>nativeActualAngularConnection G q.1 w i) s:=
    (the_actual_angular_connection_of_a_smooth_nondegenerate_original_chart_is_jointly_smooth G s.1 w i gs ns).comp s (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_const))
  have two (r:J→Y)(rh:ContDiffAt ℝ ∞ r s):ContDiffAt ℝ ∞ (fun q:J=>nativeActualAngularConnection G q.2.1 (v q) (r q)) s:=
    by
      let read:J→Y×Y×Y:=fun q=>(q.2.1,v q,r q)
      let conn:Y×Y×Y→Y:=fun z=>nativeActualAngularConnection G z.1 z.2.1 z.2.2
      have hread:ContDiffAt ℝ ∞ read s:=contDiffAt_snd.fst.prodMk (vp.contDiffAt.prodMk rh)
      have hc:ContDiffAt ℝ ∞ conn (read s):=
        the_actual_angular_connection_of_a_smooth_nondegenerate_original_chart_is_jointly_smooth G s.2.1 (v s) (r s) gt nt
      exact hc.comp s hread
  have g₁:=one e₁
  have g₂:=one e₂
  have h₁:=two (fun q:J=>q.2.2.1) (by fun_prop)
  have h₂:=two (fun q:J=>q.2.2.2) (by fun_prop)
  refine (show ContDiffAt ℝ ∞ (nativeAngularFirstJetEquation G w) s from ?_).of_le (by simp)
  change ContDiffAt ℝ ∞ (fun q:J=>(w,v q,nativeAngularTwoColumns q.2.2.1 q.2.2.2 (nativeActualAngularConnection G q.1 w e₁)-nativeActualAngularConnection G q.2.1 (v q) q.2.2.1,nativeAngularTwoColumns q.2.2.1 q.2.2.2 (nativeActualAngularConnection G q.1 w e₂)-nativeActualAngularConnection G q.2.1 (v q) q.2.2.2)) s
  exact contDiffAt_const.prodMk (vp.contDiffAt.prodMk (((g₁.fst.smul (by fun_prop)).add (g₁.snd.smul (by fun_prop))).sub h₁ |>.prodMk (((g₂.fst.smul (by fun_prop)).add (g₂.snd.smul (by fun_prop))).sub h₂)))

/-- A single coordinate isometry of a smooth positive original two-slot
metric which fixes the genuine first jet at p fixes an entire room.
Uniqueness is applied on the compact UNION of the two actual trajectories
for each nearby endpoint, not with a postulated uniform bound on a
family of geodesics or on the original return times. -/
theorem a_true_local_angular_isometry_with_identity_first_jet_fixes_a_whole_neighbourhood_for_its_same_actual_metric
    (G:Y→B)(F:Y→Y)(p:Y)(fp:F p=p)(fi:fderiv ℝ F p=ContinuousLinearMap.id ℝ Y)
    (room:Set Y)(op:IsOpen room)(pin:p∈room)
    (source:∀z∈room,ContDiffAt ℝ ∞ G z ∧ ∀v:Y,v≠0→0<G z v v)
    (target:∀z∈room,ContDiffAt ℝ ∞ G (F z) ∧ (∀v:Y,v≠0→0<G (F z) v v) ∧ ∀u v,G (F z) u v=G (F z) v u)
    (sm:∀z∈room,ContDiffAt ℝ ∞ F z)
    (phys:∀z∈room,∀u v,G (F z) (fderiv ℝ F z u) (fderiv ℝ F z v)=G z u v):
    F=ᶠ[𝓝 p]id:=by
  classical
  obtain ⟨b,bp,sub⟩:=Metric.mem_nhds_iff.mp (op.mem_nhds pin)
  filter_upwards [Metric.ball_mem_nhds p bp] with z hz
  let w:=z-p
  let r:=fun t:ℝ=>p+t • w
  have wsmall:‖w‖<b:=by simpa [w,dist_eq_norm,Metric.mem_ball] using hz
  have segment(t:ℝ)(ht:t∈Icc (0:ℝ) 1):r t∈room:=by
    apply sub
    rw [Metric.mem_ball,dist_eq_norm]
    change ‖p+t • w-p‖<b
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt wsmall
  have dr(t:ℝ):HasDerivAt r w t:=by simpa only [one_smul] using ((hasDerivAt_id' t).smul_const w).const_add p
  let D:=fderiv ℝ F
  let u:=fun t:ℝ=>((r t,F (r t),D (r t) e₁,D (r t) e₂):J)
  let v:=fun t:ℝ=>((r t,r t,e₁,e₂):J)
  let V:=nativeAngularFirstJetEquation G w
  have dual(x:Y)(h:x∈room)(a:Y):nativeAngularTwoColumns (D x e₁) (D x e₂) a=D x a:=(nativeLinearAngularRead (D x) a).symm
  have du(t:ℝ)(ht:t∈Icc (0:ℝ) 1):HasDerivAt u (V (u t)) t:=by
    let x:=r t
    have hx:x∈room:=segment t ht
    have s:=(sm x hx)
    have dx:=s.differentiableAt (by simp)
    have jx:=(s.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
    have sur:Surjective (D x):=by
      apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=(D x).toLinearMap) rfl).mp
      apply (injective_iff_map_eq_zero _).mpr
      intro l hh
      by_contra n
      have q:=phys x hx l l
      change G (F x) (D x l) (D x l)=G x l l at q
      change (D x) l=0 at hh
      have qa := congrArg (fun z:Y=>G (F x) z z) hh
      have qzero : G x l l = 0 := q.symm.trans (qa.trans (by simp))
      exact ((source x hx).2 l n).ne' qzero
    have germ:∀ᶠ y in 𝓝 x,∀i j,G (F y) (D y i) (D y j)=G y i j:=
      Filter.mem_of_superset (op.mem_nhds hx) (fun y hy=>phys y hy)
    have conn(a:Y):fderiv ℝ D x w a=D x (nativeActualAngularConnection G x w a)-
        nativeActualAngularConnection G (F x) (D x w) (D x a):=
      an_actual_smooth_local_angular_isometry_intertwines_the_connection_of_that_same_positive_metric G F x (source x hx).1 (target x hx).1 s sur (source x hx).2 (target x hx).2.1 (target x hx).2.2 germ w a
    have col(a:Y):HasDerivAt (fun t:ℝ=>D (r t) a) (fderiv ℝ D x w a) t:=by
      have outer:HasFDerivAt D (fderiv ℝ D x) (r t):=jx.hasFDerivAt
      have comp:HasDerivAt (D∘r) ((fderiv ℝ D x) w) t:=outer.comp_hasDerivAt t (dr t)
      have zero:HasDerivAt (fun _:ℝ=>a) (0:Y) t:=hasDerivAt_const t a
      simpa only [Function.comp_apply,map_zero,add_zero,zero_add] using comp.clm_apply zero
    have main:HasDerivAt (F∘r) (D x w) t:=dx.hasFDerivAt.comp_hasDerivAt t (dr t)
    have q:=(dr t).prodMk (main.prodMk ((col e₁).prodMk (col e₂)))
    change HasDerivAt u (w,nativeAngularTwoColumns (D x e₁) (D x e₂) w,
      nativeAngularTwoColumns (D x e₁) (D x e₂) (nativeActualAngularConnection G x w e₁)-nativeActualAngularConnection G (F x) (nativeAngularTwoColumns (D x e₁) (D x e₂) w) (D x e₁),
      nativeAngularTwoColumns (D x e₁) (D x e₂) (nativeActualAngularConnection G x w e₂)-nativeActualAngularConnection G (F x) (nativeAngularTwoColumns (D x e₁) (D x e₂) w) (D x e₂)) t
    simp only [dual x hx,←conn]
    exact q
  have rep(a:Y):nativeAngularTwoColumns e₁ e₂ a=a:=(nativeAngularAxisRead a).symm
  have dv(t:ℝ):HasDerivAt v (V (v t)) t:=by
    have q:=(dr t).prodMk ((dr t).prodMk ((hasDerivAt_const t e₁).prodMk (hasDerivAt_const t e₂)))
    simpa only [V,v,nativeAngularFirstJetEquation,rep,sub_self] using q
  have uc:ContinuousOn u (Icc (0:ℝ) 1):=fun t ht=>(du t ht).continuousAt.continuousWithinAt
  have vc:ContinuousOn v (Icc (0:ℝ) 1):=fun t _=>(dv t).continuousAt.continuousWithinAt
  let K:=u '' Icc (0:ℝ) 1 ∪ v '' Icc (0:ℝ) 1
  have cp:IsCompact K:=(isCompact_Icc.image_of_continuousOn uc).union (isCompact_Icc.image_of_continuousOn vc)
  have ll:LocallyLipschitzOn K V:=by
    intro x hx
    have g:ContDiffAt ℝ ∞ G x.1 ∧ ContDiffAt ℝ ∞ G x.2.1 ∧ nativeAngularMatrixDet (G x.1)≠0 ∧ nativeAngularMatrixDet (G x.2.1)≠0:=by
      rcases hx with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
      · have h:=segment t ht
        exact ⟨(source _ h).1,(target _ h).1,the_genuine_positive_angular_gram_has_nonzero_native_matrix_determinant _ (source _ h).2,the_genuine_positive_angular_gram_has_nonzero_native_matrix_determinant _ (target _ h).2.1⟩
      · have h:=source _ (segment t ht)
        have q:=the_genuine_positive_angular_gram_has_nonzero_native_matrix_determinant _ h.2
        exact ⟨h.1,h.1,q,q⟩
    obtain ⟨L,S,os,lip⟩:=(nativeAngularFirstJetEquation_regular G w x g.1 g.2.1 g.2.2.1 g.2.2.2).exists_lipschitzOnWith
    exact ⟨L,S,mem_nhdsWithin_of_mem_nhds os,lip⟩
  obtain ⟨L,lip⟩:=LocallyLipschitzOn.exists_lipschitzOnWith_of_compact cp ll
  have uv:u 0=v 0:=by simp [u,v,r,D,fp,fi]
  have agree:EqOn u v (Icc (0:ℝ) 1):=ODE_solution_unique_of_mem_Icc_right
    (v:=fun _=>V) (s:=fun _=>K) (fun _ _=>lip) uc
    (fun t ht=>(du t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht=>Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩) vc
    (fun t _=>(dv t).hasDerivWithinAt) (fun t ht=>Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩) uv
  have one: F (r 1)=r 1:=congrArg (fun j:J=>j.2.1) (agree (show (1:ℝ)∈Icc 0 1 by simp))
  simpa [r,w] using one
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_true_local_angular_isometry_with_identity_first_jet_fixes_a_whole_neighbourhood_for_its_same_actual_metric