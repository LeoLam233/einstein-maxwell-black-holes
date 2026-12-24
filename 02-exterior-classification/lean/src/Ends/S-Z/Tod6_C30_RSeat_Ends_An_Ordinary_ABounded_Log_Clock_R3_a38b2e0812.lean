import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Compactness.Compact
open Function Filter Set Metric Topology
open scoped Topology
namespace EMClassification.C30RSeatEnds
noncomputable section
set_option maxHeartbeats 0

/-- A one-sided physical implicit-graph criterion.  At a boundary
parameter b it needs just the single real transverse derivative at the
prescribed root u, and joint continuity in an open room. In particular
one need not be able to differentiate the globally re-indexed angle
chart or extend the positive logarithmic height to zero radius. There
is only ONE zero in that room over the positive side D, by the separate
chronological argument. Every arbitrarily small physical interval gets
its own two signed test points from the original derivative; compact
projection controls the height at positive radius. -/
theorem a_continuous_original_scalar_near_one_transverse_axis_root_and_single_valued_positive_fibres_determine_a_continuous_positive_recut_with_its_prescribed_limit
    {B:Type*}[TopologicalSpace B](D:Set B)(b:B)(u:ℝ)(f:B×ℝ→ℝ)
    (S:Set (B×ℝ))(so:IsOpen S)(bs:(b,u)∈S)
    (fc:ContinuousOn f S)(zero:f (b,u)=0)
    (transverse:fderiv ℝ (fun s:ℝ=>f (b,s)) u 1≠0)
    (unique:∀z∈D,∀a₁ a₂:ℝ,(z,a₁)∈S→(z,a₂)∈S→f (z,a₁)=0→f (z,a₂)=0→a₁=a₂):
    ∃V:Set B,IsOpen V ∧ b∈V ∧ ∃v:B→ℝ,ContinuousOn v (D∩V) ∧
      (∀z∈D∩V,(z,v z)∈S ∧ f (z,v z)=0) ∧ Tendsto v (𝓝[D] b) (𝓝 u):=by
  classical
  let g:=fun s:ℝ=>f (b,s)
  have sign(N:Set ℝ)(nb:N∈𝓝 u):(∃s∈N,g s<0) ∧ ∃s∈N,0<g s:=by
    constructor
    · by_contra! neg
      have extr:IsLocalMin g u:=by
        filter_upwards [nb] with z hz
        simpa only [show g u=0 from zero] using (neg z hz)
      exact transverse (by rw [extr.fderiv_eq_zero];rfl)
    · by_contra! pos
      have extr:IsLocalMax g u:=by
        filter_upwards [nb] with z hz
        simpa only [show g u=0 from zero] using (pos z hz)
      exact transverse (by rw [extr.fderiv_eq_zero];rfl)
  have rooms(N:Set ℝ)(nb:N∈𝓝 u):
      ∃I:Set ℝ,IsCompact I ∧ I⊆N ∧ ∃V:Set B,IsOpen V ∧ b∈V ∧
        V×ˢI⊆S ∧ ∀z∈V,∃s∈I,f (z,s)=0:=by
    obtain ⟨Q,qh,R,rh,box⟩:=mem_nhds_prod_iff.mp (so.mem_nhds bs)
    obtain ⟨d,dp,ball⟩:=Metric.mem_nhds_iff.mp (inter_mem rh nb)
    let I:=Icc (u-d/2) (u+d/2)
    have iN:I⊆R∩N:=by
      intro s hs
      apply ball
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have iu:I∈𝓝 u:=Icc_mem_nhds (by linarith) (by linarith)
    obtain ⟨⟨lo,li,ln⟩,⟨hi,hiI,hn⟩⟩:=sign I iu
    have qp:b∈Q:=mem_of_mem_nhds qh
    have one(s:ℝ)(hs:s∈I):ContinuousAt (fun z:B=>f (z,s)) b:=by
      have st:(b,s)∈S:=box ⟨qp,(iN hs).1⟩
      have pair : ContinuousAt (fun z:B=>(z,s)) b := continuousAt_id.prodMk continuousAt_const
      exact ((fc (b,s) st).continuousAt (so.mem_nhds st)).comp (f:=fun z:B=>(z,s)) pair
    have nbd:{z:B|z∈Q ∧ f (z,lo)<0 ∧ 0<f (z,hi)}∈𝓝 b:=by
      filter_upwards [qh,(one lo li).tendsto.eventually (Iio_mem_nhds ln),(one hi hiI).tendsto.eventually (Ioi_mem_nhds hn)] with z zq low high
      exact ⟨zq,low,high⟩
    obtain ⟨V,vg,vo,bv⟩:=mem_nhds_iff.mp nbd
    refine ⟨I,isCompact_Icc,fun s hs=>(iN hs).2,V,vo,bv,?_,?_⟩
    · exact fun z hz=>box ⟨(vg hz.1).1,(iN hz.2).1⟩
    · intro z zv
      have c:ContinuousOn (fun s:ℝ=>f (z,s)) I:=fc.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs=>box ⟨(vg zv).1,(iN hs).1⟩)
      exact isPreconnected_Icc.intermediate_value li hiI c ⟨(vg zv).2.1.le,(vg zv).2.2.le⟩
  let v:=fun z:B=>if h:∃a:ℝ,(z,a)∈S ∧ f (z,a)=0 then h.choose else 0
  have takes(z:B)(zd:z∈D)(a:ℝ)(sa:(z,a)∈S)(za:f (z,a)=0):v z=a:=by
    have yes:∃x:ℝ,(z,x)∈S ∧ f (z,x)=0:=⟨a,sa,za⟩
    simp only [v,dif_pos yes]
    exact unique z zd _ a yes.choose_spec.1 sa yes.choose_spec.2 za
  obtain ⟨I,ic,_,V,vo,bV,room,supply⟩:=rooms univ univ_mem
  have result(z:B)(zd:z∈D)(zv:z∈V):v z∈I ∧ (z,v z)∈S ∧ f (z,v z)=0:=by
    obtain ⟨a,ai,az⟩:=supply z zv
    have sa:(z,a)∈S:=room ⟨zv,ai⟩
    rw [takes z zd a sa az]
    exact ⟨ai,sa,az⟩
  refine ⟨V,vo,bV,v,?_,fun z hz=>(result z hz.1 hz.2).2,?_⟩
  · let X:=↥(D∩V)
    let Y:=↥I
    letI :CompactSpace Y:=isCompact_iff_compactSpace.mp ic
    let lift:=fun w:X×Y=>(w.1.val,w.2.val)
    have liftC:Continuous lift:=(continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
    have inside(w:X×Y):lift w∈S:=room ⟨w.1.property.2,w.2.property⟩
    have cw:Continuous (f∘lift):=fc.comp_continuous liftC inside
    let onDomain:=fun z:X=>v z.val
    have onc:Continuous onDomain:=by
      apply continuous_iff_isClosed.mpr
      intro L lc
      let W:Set (X×Y):=(f∘lift) ⁻¹' ({0}:Set ℝ) ∩ (fun w:X×Y=>w.2.val) ⁻¹' L
      have wcl:IsClosed W:=(isClosed_singleton.preimage cw).inter (lc.preimage (continuous_subtype_val.comp continuous_snd))
      have eq:onDomain ⁻¹' L=Prod.fst '' W:=by
        ext z;constructor
        · intro h
          have hit:=result z.val z.property.1 z.property.2
          exact ⟨(z,⟨v z.val,hit.1⟩),⟨hit.2.2,h⟩,rfl⟩
        · rintro ⟨⟨y,a⟩,⟨zero,member⟩,eq⟩
          change y=z at eq;subst y
          have val:onDomain z=a.val:=takes z.val z.property.1 a.val (inside (z,a)) zero
          change onDomain z∈L
          rwa [val]
      rw [eq]
      exact isClosedMap_fst_of_compactSpace _ wcl
    exact continuousOn_iff_continuous_restrict.mpr onc
  · intro N nb
    obtain ⟨I,_,iN,U,uo,ub,sub,roots⟩:=rooms N nb
    change {z : B | v z ∈ N} ∈ 𝓝[D] b
    have hD : D ∈ 𝓝[D] b := self_mem_nhdsWithin
    have hU : U ∈ 𝓝[D] b := mem_nhdsWithin_of_mem_nhds (uo.mem_nhds ub)
    filter_upwards [hD,hU] with z zd zu
    obtain ⟨a,ai,az⟩:=roots z zu
    change v z∈N
    rw [takes z zd a (sub ⟨zu,ai⟩) az]
    exact iN ai
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_continuous_original_scalar_near_one_transverse_axis_root_and_single_valued_positive_fibres_determine_a_continuous_positive_recut_with_its_prescribed_limit
