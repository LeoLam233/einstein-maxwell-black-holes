import C30RSeatEndsTheGenuineAngularMetricIsometryWithIdentityFirstJetAtOneMarkFixesAnEntireOriginalCoordinateRoomByUniqueRealFirstJetEvolutionR4
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Connected.Clopen

open Set Filter Function
open scoped Manifold Topology ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
set_option maxHeartbeats 0
local notation "Y" => ℝ×ℝ
local notation "AngModel" => 𝓘(ℝ,ℝ×ℝ)
local notation "B" => (Y→L[ℝ]Y→L[ℝ]ℝ)
variable {E:Type*}[TopologicalSpace E][ChartedSpace Y E][IsManifold AngModel ∞ E][T2Space E]

private theorem native_angular_written_transform_at_the_source_and_target
    (F:E→E)(fs:ContMDiff AngModel AngModel ∞ F)(p:E)(q:E)(hq:q∈(chartAt Y p).source)(ht:F q∈(chartAt Y p).source):
    let c:=chartAt Y p;let A:=c∘F∘c.symm;let y:=c q
    ContDiffAt ℝ ∞ A y ∧
    (∀u:Y,fderiv ℝ A y u=mfderiv AngModel AngModel c (F q) (mfderiv AngModel AngModel F q (mfderiv AngModel AngModel c.symm y u))) ∧
    ∀u:Y,mfderiv AngModel AngModel c q (mfderiv AngModel AngModel c.symm y u)=u:=by
  intro c A y
  have hy:y∈c.target:=c.map_source hq
  have atq:c.symm y=q:=c.left_inv hq
  have s:ContMDiffAt AngModel AngModel ∞ c.symm y:=(contMDiffOn_chart_symm (I:=AngModel) (x:=p)).contMDiffAt (c.open_target.mem_nhds hy)
  have r(p':E)(h:p'∈c.source):ContMDiffAt AngModel AngModel ∞ c p':=(contMDiffOn_chart (I:=AngModel) (x:=p)).contMDiffAt (c.open_source.mem_nhds h)
  have z:ContMDiffAt AngModel AngModel ∞ A y:=by
    apply ContMDiffAt.comp y (show ContMDiffAt AngModel AngModel ∞ c (F (c.symm y)) from (congrArg F atq).symm ▸ r _ ht)
    exact fs.contMDiffAt.comp y s
  have a:MDifferentiableAt AngModel AngModel c (F (c.symm y)):= (congrArg F atq).symm ▸ (r _ ht).mdifferentiableAt (by simp)
  have f:MDifferentiableAt AngModel AngModel F (c.symm y):=fs.contMDiffAt.mdifferentiableAt (by simp)
  have v:=s.mdifferentiableAt (by simp)
  refine ⟨contMDiffAt_iff_contDiffAt.mp z,?_,?_⟩
  · intro u
    change fderiv ℝ (c∘(F∘c.symm)) y u=_
    have ex : mfderiv AngModel AngModel (c∘(F∘c.symm)) y = fderiv ℝ (c∘(F∘c.symm)) y := mfderiv_eq_fderiv
    have c1 := mfderiv_comp_apply y a (f.comp y v) u
    have c2 := mfderiv_comp_apply y f v u
    have c3 := congrArg (fun w:Y=>mfderiv AngModel AngModel c (F (c.symm y)) w) c2
    have c4 := (congrArg (fun L:Y→L[ℝ]Y=>L u) ex).symm.trans (c1.trans c3)
    let V:Y := mfderiv AngModel AngModel c.symm y u
    let both : E→Y := fun w=>mfderiv AngModel AngModel c (F w) (mfderiv AngModel AngModel F w V)
    exact c4.trans (congrArg both atq)
  · intro u
    have eq:c∘c.symm=ᶠ[𝓝 y]id:=Filter.mem_of_superset (c.open_target.mem_nhds hy) (fun z hz=>c.right_inv hz)
    have k:=congrArg (fun l:Y→L[ℝ]Y=>l u) (eq.mfderiv_eq (I:=AngModel) (I':=AngModel))
    rw [mfderiv_comp y (atq.symm ▸ (r _ hq).mdifferentiableAt (by simp)) v,atq,mfderiv_id] at k
    exact k

/-- All uses of the local ODE get the input tensor from precisely the
chart being used.  No pre-established first-jet rigidity is supplied. -/
theorem local_fixed_native_first_jet_in_the_same_angular_chart_of_a_physical_isometry_implies_a_fixed_neighbourhood
    (γ:E→B)(G:E→Y→B)
    (positive:∀p v,v≠0→0<γ p v v)(symm:∀p v w,γ p v w=γ p w v)
    (read:∀p q,q∈(chartAt Y p).source→∀v w,γ q v w=G p (chartAt Y p q)
      (mfderiv AngModel AngModel (chartAt Y p) q v) (mfderiv AngModel AngModel (chartAt Y p) q w))
    (gs:∀p x,x∈(chartAt Y p).target→ContDiffAt ℝ ∞ (G p) x)
    (F:E→E)(fs:ContMDiff AngModel AngModel ∞ F)
    (isom:∀q u v,γ (F q) (mfderiv AngModel AngModel F q u) (mfderiv AngModel AngModel F q v)=γ q u v)
    (p:E)(fp:F p=p)
    (j:fderiv ℝ ((chartAt Y p)∘F∘(chartAt Y p).symm) (chartAt Y p p)=ContinuousLinearMap.id ℝ Y):
    F=ᶠ[𝓝 p]id:=by
  let c:=chartAt Y p
  let A:=c∘F∘c.symm
  let z:=c p
  have pp:p∈c.source:=mem_chart_source Y p
  have cz:z∈c.target:=c.map_source pp
  have aq:A z=z:=by simp [A,z,Function.comp_apply,c.left_inv pp,fp]
  let O:={x:Y|x∈c.target ∧ F (c.symm x)∈c.source}
  have op:IsOpen O:=by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have k:ContinuousAt (F∘c.symm) x:=fs.continuous.continuousAt.comp (c.symm.continuousAt hx.1)
    filter_upwards [c.open_target.mem_nhds hx.1,k.eventually (c.open_source.mem_nhds hx.2)] with z hz hit
    exact ⟨hz,hit⟩
  have zo:z∈O:=⟨cz,by rwa [c.left_inv pp,fp]⟩
  have coef(q:E)(h:q∈c.source):
      (∀u:Y,u≠0→0<G p (c q) u u) ∧ (∀u v,G p (c q) u v=G p (c q) v u):=by
    have rows:∀u:Y,mfderiv AngModel AngModel c q (mfderiv AngModel AngModel c.symm (c q) u)=u:=
      (native_angular_written_transform_at_the_source_and_target id contMDiff_id p q h h).2.2
    let J:=mfderiv AngModel AngModel c.symm (c q)
    have e(u v:Y):γ q (J u) (J v)=G p (c q) u v:=by
      exact (read p q h (J u) (J v)).trans (congrArg₂ (fun a b:Y=>G p (c q) a b) (rows u) (rows v))
    refine ⟨?_,?_⟩
    · intro u ne
      have nz:J u≠0:=by
        intro n
        apply ne
        have equal:=congrArg (mfderiv AngModel AngModel c q) n
        exact (rows u).symm.trans (equal.trans ((mfderiv AngModel AngModel c q).map_zero))
      exact e u u ▸ positive q (J u) nz
    · intro u v;rw [←e u v,←e v u];exact symm _ _ _
  have phys(x:Y)(hx:x∈O):∀u v,G p (A x) (fderiv ℝ A x u) (fderiv ℝ A x v)=G p x u v:=by
    let q:=c.symm x
    have hq:q∈c.source:=c.map_target hx.1
    have y:c q=x:=c.right_inv hx.1
    obtain ⟨_,d,iv⟩:=native_angular_written_transform_at_the_source_and_target F fs p q hq hx.2
    rw [y] at d iv
    intro u v
    let J:=mfderiv AngModel AngModel c.symm x
    change G p (c (F q)) (fderiv ℝ A x u) (fderiv ℝ A x v)=G p x u v
    let DF:=mfderiv AngModel AngModel F q
    let CQ:=mfderiv AngModel AngModel c (F q)
    have p1:=congrArg₂ (fun a b:Y=>G p (c (F q)) a b) (d u) (d v)
    have p2:=read p (F q) hx.2 (DF (J u)) (DF (J v))
    have p3:=isom q (J u) (J v)
    have p4:=read p q hq (J u) (J v)
    have p5:=congrArg₂ (fun a b:Y=>G p (c q) a b) (iv u) (iv v)
    exact p1.trans (p2.symm.trans (p3.trans (p4.trans (p5.trans (congrArg (fun t=>G p t u v) y)))))
  have same:A=ᶠ[𝓝 z]id:=a_true_local_angular_isometry_with_identity_first_jet_fixes_a_whole_neighbourhood_for_its_same_actual_metric (G p) A z aq j O op zo
    (fun x hx=>⟨gs p x hx.1,(c.right_inv hx.1) ▸ (coef (c.symm x) (c.map_target hx.1)).1⟩)
    (fun x hx=>⟨gs p _ (c.map_source hx.2),(coef (F (c.symm x)) hx.2).1,(coef (F (c.symm x)) hx.2).2⟩)
    (fun x hx=>(c.right_inv hx.1) ▸ (native_angular_written_transform_at_the_source_and_target F fs p (c.symm x) (c.map_target hx.1) hx.2).1) phys
  have target:∀ᶠ q in 𝓝 p,F q∈c.source:=fs.continuous.continuousAt.eventually (c.open_source.mem_nhds (fp.symm ▸ pp))
  filter_upwards [c.open_source.mem_nhds pp,target,(c.continuousAt pp).tendsto.eventually same] with q hq hF hit
  change F q=q
  apply c.injOn hF hq
  change c (F (c.symm (c q)))=c q at hit
  rwa [c.left_inv hq] at hit

/-- For limit points of an open fixed patch use the SAME receiving chart;
its coordinate derivative is continuous and equals Id on the patch.
This makes the angular fixed *germ*, not just the value, closed as
well as open, with no need for an independent analytic continuation
hypothesis. -/
theorem an_original_smooth_physical_angular_isometry_with_one_fixed_first_jet_fixes_its_entire_real_connected_component
    (γ:E→B)(G:E→Y→B)
    (positive:∀p v,v≠0→0<γ p v v)(symm:∀p v w,γ p v w=γ p w v)
    (read:∀p q,q∈(chartAt Y p).source→∀v w,γ q v w=G p (chartAt Y p q)
      (mfderiv AngModel AngModel (chartAt Y p) q v) (mfderiv AngModel AngModel (chartAt Y p) q w))
    (gs:∀p x,x∈(chartAt Y p).target→ContDiffAt ℝ ∞ (G p) x)
    (F:E→E)(fs:ContMDiff AngModel AngModel ∞ F)
    (isom:∀q u v,γ (F q) (mfderiv AngModel AngModel F q u) (mfderiv AngModel AngModel F q v)=γ q u v)
    (K:Set E)(conn:IsConnected K)(p:E)(hp:p∈K)(fp:F p=p)
    (j:mfderiv AngModel AngModel F p=ContinuousLinearMap.id ℝ Y):∀q∈K,F q=q:=by
  classical
  let Z:={x:E|F x=x}
  let U:=interior Z
  have closed:IsClosed Z:=isClosed_eq fs.continuous continuous_id
  have opened:IsOpen U:=isOpen_interior
  have spread:=local_fixed_native_first_jet_in_the_same_angular_chart_of_a_physical_isometry_implies_a_fixed_neighbourhood γ G positive symm read gs F fs isom
  have h0:p∈U:=by
    let c:=chartAt Y p
    have z:p∈c.source:=mem_chart_source Y p
    obtain ⟨_,D,iv⟩:=native_angular_written_transform_at_the_source_and_target F fs p p z (fp.symm ▸ z)
    have jac:fderiv ℝ (c∘F∘c.symm) (c p)=ContinuousLinearMap.id ℝ Y:=by
      apply ContinuousLinearMap.ext
      intro u
      have d := D u
      rw [fp,j] at d
      exact d.trans (iv u)
    exact mem_interior_iff_mem_nhds.mpr (spread p fp jac)
  have shut:IsClosed U:=by
    refine isClosed_of_closure_subset ?_
    intro z hz
    have zv:F z=z:=closed.closure_subset_iff.mpr (interior_subset : U⊆Z) hz
    let c:=chartAt Y z
    let A:=c∘F∘c.symm
    have hs:z∈c.source:=mem_chart_source Y z
    have sr:ContDiffAt ℝ ∞ A (c z):=(native_angular_written_transform_at_the_source_and_target F fs z z hs (zv.symm ▸ hs)).1
    have jc:ContinuousAt (fderiv ℝ A∘c) z:=(sr.fderiv_right (m:=0) (by simp)).continuousAt.comp (c.continuousAt hs)
    haveI : NeBot (𝓝[U] z):=mem_closure_iff_nhdsWithin_neBot.mp hz
    have eqOnFixed:(fderiv ℝ A∘c)=ᶠ[𝓝[U] z] fun _:E=>ContinuousLinearMap.id ℝ Y:=by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (c.open_source.mem_nhds hs)] with x xu xs
      have xt:c x∈c.target:=c.map_source xs
      have iv:Tendsto c.symm (𝓝 (c x)) (𝓝 x):=by
        simpa only [c.left_inv xs] using (c.symm.continuousAt xt).tendsto
      have ab:A=ᶠ[𝓝 (c x)] id:=by
        filter_upwards [c.open_target.mem_nhds xt,iv.eventually (opened.mem_nhds xu)] with y hY hU
        change c (F (c.symm y))=y
        have v:F (c.symm y)=c.symm y:=(interior_subset : U⊆Z) hU
        rw [v,c.right_inv hY]
      change fderiv ℝ A (c x)=_
      rw [ab.fderiv_eq (𝕜:=ℝ), fderiv_id]
    have j0:fderiv ℝ A (c z)=ContinuousLinearMap.id ℝ Y:=
      tendsto_nhds_unique (jc.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' eqOnFixed.symm)
    exact mem_interior_iff_mem_nhds.mpr (spread z zv j0)
  letI :ConnectedSpace K:=Subtype.connectedSpace conn
  have hu:IsClopen ((Subtype.val:K→E)⁻¹' U):=⟨shut.preimage continuous_subtype_val,opened.preimage continuous_subtype_val⟩
  have complete:((Subtype.val:K→E)⁻¹' U)=univ:=hu.eq_univ ⟨⟨p,hp⟩,h0⟩
  intro q hq
  have mem:(⟨q,hq⟩:K)∈(Subtype.val:K→E)⁻¹'U:=complete ▸ mem_univ _
  exact (interior_subset : U⊆Z) mem
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.an_original_smooth_physical_angular_isometry_with_one_fixed_first_jet_fixes_its_entire_real_connected_component