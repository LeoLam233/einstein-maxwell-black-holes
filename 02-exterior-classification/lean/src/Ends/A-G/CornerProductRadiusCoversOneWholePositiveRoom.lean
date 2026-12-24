import C30RSeatEndsOriginalDoubleAxisCutHeight
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Maps.Proper.Basic
open Set Function Filter Metric Topology
open scoped Topology ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section

private theorem continuous_selected_zero_in_a_compact_interval {A X:Type*}
    [TopologicalSpace X][TopologicalSpace A][CompactSpace A]
    (f:X→A)(v:X×A→ℝ)(vc:Continuous v)(root:∀x,v (x,f x)=0)(only:∀x a,v (x,a)=0→f x=a):
    Continuous f:=by
  apply continuous_iff_isClosed.mpr
  intro K kc
  have cl:IsClosed (v ⁻¹' ({0}:Set ℝ)∩(Prod.snd ⁻¹' K)):= (isClosed_singleton.preimage vc).inter (kc.preimage continuous_snd)
  have eq:f ⁻¹' K=Prod.fst '' (v ⁻¹' ({0}:Set ℝ) ∩ (Prod.snd ⁻¹' K)):=by
    ext x;constructor
    · intro h;exact ⟨(x,f x),⟨root x,h⟩,rfl⟩
    · rintro ⟨⟨z,a⟩,⟨zero,hit⟩,hh⟩
      change z=x at hh;subst x
      change f z∈K
      rw [only z a zero];exact hit
  rw [eq];exact isClosedMap_fst_of_compactSpace _ cl

/-- The radius here is the true product of the two outward normal
parameters, even at a change of which axis the old section meets.
A positive slope of the section equation B=b(A,y) on its true
germ yields *all* sufficiently small positive products, once each, on
one fixed angular room. The inverse depends jointly and continuously
on the angle and the product. No derivative (or boundedness) of the
logarithmic height at product zero occurs. -/
theorem the_opposite_normal_section_graph_covers_one_entire_uniform_positive_product_radius_room_exactly_once_and_its_actual_root_is_jointly_continuous
    {Y:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y](b:ℝ×Y→ℝ)(o:Y)
    (zero:b (0,o)=0)(reg:∀ᶠ z in 𝓝 ((0:ℝ),o),DifferentiableAt ℝ b z ∧ 0<fderiv ℝ b z (1,0))
    (W:Set ((ℝ×Y)×ℝ))(near:W∈𝓝 ((0,o),0)):
    ∃a>0,∃δ>0,∃V:Set Y,IsOpen V ∧ o∈V ∧
      ∃A:↥(Ioo (0:ℝ) δ)×↥V→ℝ,Continuous A ∧
        ∀z,let s:=z.1.val;let y:=z.2.val;let u:=A z
          u∈Ioo 0 a ∧ 0<b (u,y) ∧ u*b (u,y)=s ∧ ((u,y),b (u,y))∈W ∧
          (∀v∈Icc (0:ℝ) a,v*b (v,y)=s→v=u):=by
  classical
  have eq0:(((0:ℝ),o),b (0,o))=(((0:ℝ),o),0):=Prod.ext rfl zero
  let graph:=fun z:ℝ×Y=>(z,b z)
  have n:Tendsto graph (𝓝 (0,o)) (𝓝 ((0,o),0)):=eq0 ▸ (continuousAt_id.prodMk reg.self_of_nhds.1.continuousAt).tendsto
  obtain ⟨R,Rp,room⟩:=Metric.mem_nhds_iff.mp (reg.and (n.eventually near))
  let a:=R/2; have ap:0<a:=by dsimp [a];linarith
  have ar:a<R:=by dsimp [a];linarith
  have get(t:ℝ)(ht:t∈Icc (0:ℝ) a)(y:Y)(hy:dist y o<a):DifferentiableAt ℝ b (t,y) ∧
      0<fderiv ℝ b (t,y) (1,0) ∧ ((t,y),b (t,y))∈W:=by
    have inside:(t,y)∈ball ((0:ℝ),o) R:=by
      change max (dist t 0) (dist y o)<R
      exact max_lt_iff.mpr ⟨by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1];exact ht.2.trans_lt ar,hy.trans ar⟩
    have z:=room inside
    exact ⟨z.1.1,z.1.2,z.2⟩
  have mono(y:Y)(hy:dist y o<a):StrictMonoOn (fun r:ℝ=>b (r,y)) (Icc 0 a):=by
    have D(t:ℝ)(ht:t∈Icc (0:ℝ) a):HasDerivAt (fun s:ℝ=>b (s,y)) (fderiv ℝ b (t,y) (1,0)) t:=
      (get t ht y hy).1.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht=>(D t ht).continuousAt.continuousWithinAt
    · intro t ht
      have hi:t∈Icc 0 a:=interior_subset ht
      rw [(D t hi).deriv];exact (get t hi y hy).2.1
  have oa:dist o o<a:=by simpa using ap
  have high:0<b (a,o):=zero ▸ mono o oa (left_mem_Icc.mpr ap.le) (right_mem_Icc.mpr ap.le) ap
  let δ:=a*b (a,o)/2
  have dp:0<δ:=by exact div_pos (mul_pos ap high) (by norm_num)
  have dc:δ<a*b (a,o):=by dsimp [δ];have :=mul_pos ap high;linarith
  have bc:ContinuousAt (fun y:Y=>a*b (a,y)) o:=
    continuousAt_const.mul ((get a (right_mem_Icc.mpr ap.le) o oa).1.continuousAt.comp (continuousAt_const.prodMk continuousAt_id))
  obtain ⟨V,sub,vo,ov⟩:=_root_.mem_nhds_iff.mp (inter_mem (ball_mem_nhds o ap) (bc.eventually (Ioi_mem_nhds dc)))
  have keep(y:Y)(hy:y∈V):dist y o<a ∧ δ<a*b (a,y):=sub hy
  let X:=↥(Ioo (0:ℝ) δ)×↥V
  let A0:=↥(Icc (0:ℝ) a)
  let P:=fun (y:Y)(r:ℝ)=>r*b (r,y)
  have sale(x:X):∃u∈Ioo (0:ℝ) a,0<b (u,x.2.val) ∧ P x.2.val u=x.1.val ∧ ∀v∈Icc (0:ℝ) a,P x.2.val v=x.1.val→v=u:=by
    let y:=x.2.val;let s:=x.1.val
    have hy:=keep y x.2.property
    have pc:ContinuousOn (P y) (Icc (0:ℝ) a):=continuousOn_id.mul (fun t ht=>((get t ht y hy.1).1.continuousAt.comp (f:=fun s:ℝ=>(s,y)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt)
    have cut:s∈Icc (P y 0) (P y a):=⟨by simpa [P,s] using x.1.property.1.le,(x.1.property.2.trans hy.2).le⟩
    obtain ⟨u,hu,pu⟩:=intermediate_value_Icc ap.le pc cut
    have strict(v:ℝ)(hv:v∈Icc (0:ℝ) a)(vroot:P y v=s):0<v ∧ 0<b (v,y):=by
      have prod:0<v*b (v,y):=by change 0<P y v;rw [vroot];exact x.1.property.1
      refine ⟨lt_of_le_of_ne hv.1 (fun z=>by rw [←z,zero_mul] at prod;exact (lt_irrefl _ prod)),?_⟩
      exact pos_of_mul_pos_right prod hv.1
    have up:=strict u hu pu
    have ua:u<a:=lt_of_le_of_ne hu.2 (fun eq=>by rw [eq] at pu;exact (ne_of_gt (x.1.property.2.trans hy.2)) pu)
    have inc(v w:ℝ)(hv:v∈Icc (0:ℝ) a)(hw:w∈Icc (0:ℝ) a)(vp:0<b (v,y))(vw:v<w):P y v<P y w:=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right vw vp) (mul_le_mul_of_nonneg_left (mono y hy.1 hv hw vw).le hw.1)
    refine ⟨u,⟨up.1,ua⟩,up.2,pu,?_⟩
    intro v hv pv
    rcases lt_trichotomy v u with lo|eq|hi
    · have cmp:=inc v u hv hu (strict v hv pv).2 lo;rw [pv,pu] at cmp;exact (lt_irrefl _ cmp).elim
    · exact eq
    · have cmp:=inc u v hu hv up.2 hi;rw [pv,pu] at cmp;exact (lt_irrefl _ cmp).elim
  choose u hu bu hit only using sale
  let a0:X→A0:=fun x=>⟨u x,⟨(hu x).1.le,(hu x).2.le⟩⟩
  let v:=fun z:X×A0=>P z.1.2.val z.2.val-z.1.1.val
  have vc:Continuous v:=by
    apply continuous_iff_continuousAt.mpr
    intro z
    have run:ContinuousAt (fun z:X×A0=>(z.2.val,z.1.2.val)) z:=
      (continuous_subtype_val.comp continuous_snd).continuousAt.prodMk (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).continuousAt
    have cb:ContinuousAt b (z.2.val,z.1.2.val):=(get _ z.2.property _ (keep _ z.1.2.property).1).1.continuousAt
    exact ((continuous_subtype_val.comp continuous_snd).continuousAt.mul (cb.comp (f:=fun q:X×A0=>(q.2.val,q.1.2.val)) run)).sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).continuousAt
  letI :CompactSpace A0:=isCompact_iff_compactSpace.mp isCompact_Icc
  have uc:Continuous a0:=continuous_selected_zero_in_a_compact_interval a0 v vc (fun x=>sub_eq_zero.mpr (hit x))
    (fun x a z=>Subtype.ext ((only x a.val a.property (sub_eq_zero.mp z)).symm))
  refine ⟨a,ap,δ,dp,V,vo,ov,u,continuous_subtype_val.comp uc,?_⟩
  intro z
  exact ⟨hu z,bu z,hit z,(get _ ⟨(hu z).1.le,(hu z).2.le⟩ _ (keep _ z.2.property).1).2.2,only z⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_opposite_normal_section_graph_covers_one_entire_uniform_positive_product_radius_room_exactly_once_and_its_actual_root_is_jointly_continuous
