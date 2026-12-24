import TOD4_CORNER_ACTUAL_S1_SIGNED_TARGET_OVERLAP_TOP_FORM_R2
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

open MeasureTheory
open scoped BigOperators
/-- Degree-one germ for tests in one *specified* physical quotient chart. -/
def originalPhysicalTopDegreeReadsOneHere {Q:Type*}[TopologicalSpace Q]
    (V:(OpenPartialHomeomorph Q SpaceModel)→(SpaceModel→ℝ)→ℝ)
    (e:OpenPartialHomeomorph Q SpaceModel)(z:SpaceModel):Prop:=
  ∃ O:Set SpaceModel,IsOpen O∧z∈O∧O⊆e.target∧
    ∀(f:SpaceModel→ℝ)(K:Set SpaceModel),ContDiff ℝ ∞ f→IsCompact K→K⊆O→
      (∀x∉K,f x=0)→V e f=∫x,f x

/-- Only straight movements inside an actual convex coordinate ball are used.
Thus one can choose a *whole neighborhood* of the new center before the
new compact test density (of arbitrary shape) is specified. -/
private theorem originalPhysicalDegreeOne_moves_in_a_true_orbit_ball
    {Q:Type*}[TopologicalSpace Q](V:(OpenPartialHomeomorph Q SpaceModel)→(SpaceModel→ℝ)→ℝ)
    (e:OpenPartialHomeomorph Q SpaceModel)
    (move:∀(f:SpaceModel→ℝ)(a:SpaceModel)(K:Set SpaceModel),ContDiff ℝ ∞ f→IsCompact K→
      (∀x∉K,f x=0)→((fun w:SpaceModel×ℝ=>w.1+w.2 • a) '' (K×ˢIcc (0:ℝ) 1))⊆e.target→
      V e f=V e (fun z=>f (z-a)))
    (B:Set SpaceModel)(bo:IsOpen B)(bc:Convex ℝ B)(bt:B⊆e.target)
    {x y:SpaceModel}(xb:x∈B)(yb:y∈B)(gx:originalPhysicalTopDegreeReadsOneHere V e x):
    originalPhysicalTopDegreeReadsOneHere V e y:=by
  classical
  obtain ⟨U,uo,xu,_,done⟩:=gx
  let a:=x-y
  let U':=B ∩ ((fun z:SpaceModel=>z+a)⁻¹'(B∩U))
  have back:y+a=x:=by dsimp [a];abel
  have op:IsOpen U':=bo.inter ((bo.inter uo).preimage (continuous_id.add continuous_const))
  have yU:y∈U':=⟨yb,by change y+a∈B∩U;rw [back];exact ⟨xb,xu⟩⟩
  refine ⟨U',op,yU,fun z h=>bt h.1,?_⟩
  intro f K fs kc ku off
  let g:=fun z:SpaceModel=>f (z-a)
  let K':=(fun z:SpaceModel=>z+a) '' K
  have sweep:((fun w:SpaceModel×ℝ=>w.1+w.2 • a) '' (K×ˢIcc (0:ℝ) 1))⊆e.target:=by
    rintro _ ⟨⟨z,t⟩,⟨zk,tl,tu⟩,rfl⟩
    obtain ⟨zo,rz,_⟩:=ku zk
    have h: (1-t) • z+t • (z+a)∈B:=bc zo rz (sub_nonneg.mpr tu) tl (by ring)
    have eq:(1-t) • z+t • (z+a)=z+t • a:=by rw [sub_smul,one_smul,smul_add];abel
    apply bt
    change z + t • a ∈ B
    rw [←eq]
    exact h
  have gg:ContDiff ℝ ∞ g:=fs.comp (contDiff_id.sub contDiff_const)
  have kc':IsCompact K':=kc.image (continuous_id.add continuous_const)
  have sub:K'⊆U:=by rintro _ ⟨z,h,rfl⟩;exact (ku h).2.2
  have goff(z:SpaceModel)(kz:z∉K'):g z=0:=off _ (fun h=>kz ⟨z-a,h,sub_add_cancel _ _⟩)
  have eq:V e g=∫z,g z:=done g K' gg kc' sub goff
  calc
    V e f=V e g:=move f a K fs kc off sweep
    _=∫z,g z:=eq
    _=∫z,f z:=by simpa only [g,sub_eq_add_neg] using integral_add_right_eq_self (μ:=volume) f (-a)

/-- A compact top density in one orbit chart can be pulled into another
local degree-one room by the actual transition. Keeping its support equal
to the *specified* inverse image is essential here. -/
private theorem originalPhysicalDegreeOne_recharts_at_its_own_point
    {Q:Type*}[TopologicalSpace Q](V:(OpenPartialHomeomorph Q SpaceModel)→(SpaceModel→ℝ)→ℝ)
    (e d:OpenPartialHomeomorph Q SpaceModel)(q:Q)(qe:q∈e.source)(qd:q∈d.source)
    (move:∀(f:SpaceModel→ℝ)(K:Set SpaceModel),ContDiff ℝ ∞ f→IsCompact K→K⊆(e.symm.trans d).target→
      (∀z∉K,f z=0)→∃g:SpaceModel→ℝ,ContDiff ℝ ∞ g∧(∀z∉(e.symm.trans d).symm '' K,g z=0)∧
      (∫z,g z)=(∫z,f z)∧V e g=V d f)
    (old:originalPhysicalTopDegreeReadsOneHere V e (e q)):originalPhysicalTopDegreeReadsOneHere V d (d q):=by
  classical
  obtain ⟨U,uo,qu,_,inside⟩:=old
  let T:=e.symm.trans d
  let O:=T.target∩T.symm ⁻¹' U
  have op:IsOpen O:=T.symm.continuousOn.isOpen_inter_preimage T.open_target uo
  have qT:d q∈T.target:=⟨d.map_source qd,by change d.symm (d q)∈e.source;rwa [d.left_inv qd]⟩
  have back:T.symm (d q)=e q:=by change e (d.symm (d q))=e q;rw [d.left_inv qd]
  have qo:d q∈O:=⟨qT,by change T.symm (d q)∈U;rw [back];exact qu⟩
  refine ⟨O,op,qo,fun z h=>h.1.1,?_⟩
  intro f K fs kc ko off
  have kt:K⊆T.target:=fun z h=>(ko h).1
  obtain ⟨g,gs,goff,area,read⟩:=move f K fs kc kt off
  have k':IsCompact (T.symm '' K):=kc.image_of_continuousOn (T.symm.continuousOn.mono kt)
  have sub:T.symm '' K⊆U:=by rintro _ ⟨z,h,rfl⟩;exact (ko h).2
  exact read.symm.trans ((inside g _ gs k' sub goff).trans area)

/-- The global propagation argument in C30R eq:degree-one. At a boundary
point of the putative good set use a convex target ball in its own chart,
move from a good center inside it, then rechart at that center. No
compactness of Q or global submersion of S₁ is used. -/
theorem originalPhysicalTopDegree_one_true_remote_germ_reaches_every_chart_at_every_point_of_the_connected_original_quotient
    {Q:Type*}[TopologicalSpace Q][PreconnectedSpace Q]
    (V:(OpenPartialHomeomorph Q SpaceModel)→(SpaceModel→ℝ)→ℝ)
    (A:Set (OpenPartialHomeomorph Q SpaceModel))(cover:∀q:Q,∃e∈A,q∈e.source)
    (move:∀e∈A,∀(f:SpaceModel→ℝ)(a:SpaceModel)(K:Set SpaceModel),ContDiff ℝ ∞ f→IsCompact K→
      (∀x∉K,f x=0)→((fun w:SpaceModel×ℝ=>w.1+w.2 • a) '' (K×ˢIcc (0:ℝ) 1))⊆e.target→
      V e f=V e (fun z=>f (z-a)))
    (cross:∀e∈A,∀d∈A,∀(f:SpaceModel→ℝ)(K:Set SpaceModel),ContDiff ℝ ∞ f→IsCompact K→K⊆(e.symm.trans d).target→
      (∀z∉K,f z=0)→∃g:SpaceModel→ℝ,ContDiff ℝ ∞ g∧(∀z∉(e.symm.trans d).symm '' K,g z=0)∧
      (∫z,g z)=(∫z,f z)∧V e g=V d f)
    (seed:∃(q:Q)(e:OpenPartialHomeomorph Q SpaceModel),e∈A∧q∈e.source∧originalPhysicalTopDegreeReadsOneHere V e (e q)):
    ∀(q:Q)(e:OpenPartialHomeomorph Q SpaceModel),e∈A→q∈e.source→ originalPhysicalTopDegreeReadsOneHere V e (e q):=by
  classical
  let W:Set Q:={q|∃e∈A,q∈e.source∧originalPhysicalTopDegreeReadsOneHere V e (e q)}
  have near(q:Q)(e:OpenPartialHomeomorph Q SpaceModel)(ea:e∈A)(qe:q∈e.source):
      ∃O:Set Q,IsOpen O∧q∈O∧∀x∈O,x∈e.source∧
        (∀y∈O,originalPhysicalTopDegreeReadsOneHere V e (e x)→ originalPhysicalTopDegreeReadsOneHere V e (e y)):=by
    obtain ⟨r,rp,ball⟩:=Metric.isOpen_iff.mp e.open_target (e q) (e.map_source qe)
    let B:=Metric.ball (e q) r
    let O:=e.source∩e ⁻¹' B
    have op:IsOpen O:=e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    refine ⟨O,op,⟨qe,Metric.mem_ball_self rp⟩,?_⟩
    intro x hx
    refine ⟨hx.1,?_⟩
    intro y hy good
    exact originalPhysicalDegreeOne_moves_in_a_true_orbit_ball V e (move e ea) B Metric.isOpen_ball
      (convex_ball _ _) ball hx.2 hy.2 good
  have wo:IsOpen W:=by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    obtain ⟨e,ea,qe,g⟩:=hq
    obtain ⟨O,op,qo,all⟩:=near q e ea qe
    exact Filter.mem_of_superset (op.mem_nhds qo) (fun y hy=>⟨e,ea,(all _ hy).1,(all q qo).2 y hy g⟩)
  have no:IsOpen Wᶜ:=by
    rw [isOpen_iff_mem_nhds]
    intro q bad
    obtain ⟨e,ea,qe⟩:=cover q
    obtain ⟨O,op,qo,all⟩:=near q e ea qe
    apply Filter.mem_of_superset (op.mem_nhds qo)
    intro y hy gy
    obtain ⟨d,da,yd,g⟩:=gy
    have ry:originalPhysicalTopDegreeReadsOneHere V e (e y):=
      originalPhysicalDegreeOne_recharts_at_its_own_point V d e y yd (all y hy).1 (cross d da e ea) g
    exact bad ⟨e,ea,qe,(all y hy).2 q qo ry⟩
  obtain ⟨q,e,ea,qe,g⟩:=seed
  have full:W=univ:=(show IsClopen W from ⟨isOpen_compl_iff.mp no,wo⟩).eq_univ ⟨q,e,ea,qe,g⟩
  intro y d da yd
  have hit:y∈W:=by rw [full];exact mem_univ y
  obtain ⟨c,ca,yc,cg⟩:=hit
  exact originalPhysicalDegreeOne_recharts_at_its_own_point V c d y yc yd (cross c ca d da) cg
end
end EMClassification
#print axioms EMClassification.originalPhysicalTopDegree_one_true_remote_germ_reaches_every_chart_at_every_point_of_the_connected_original_quotient
