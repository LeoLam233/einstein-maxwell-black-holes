import C30RSeatEndsNativeAngleInverse
open Filter Set Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
local notation "Ω" => (ℝ×ℝ)

/-- Local, two-way source coverage of the actual cut (not just enclosure of
those points already in a chosen chart): use the actual inverse at the mark,
then force its old material time by the observed height equation. -/
theorem the_entire_exterior_germ_of_the_old_cut_at_one_finite_gaussian_mark_is_covered_by_the_unique_native_clock_root_on_each_arbitrarily_thin_positive_radial_and_angular_window
    {M C:Type*}[TopologicalSpace M][TopologicalSpace C][ChartedSpace Ω C]
    (D:Set M)(S:Set D)(J:ℝ→ℝ×C→M)(y:C)(t:ℝ)(p:M)(edge:J 0 (t,y)=p)
    (room:∃G:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,((0:ℝ),(t,y))∈G.source ∧
        (fun z:ℝ×(ℝ×C)=>J z.1 z.2)=ᶠ[𝓝 ((0:ℝ),(t,y))]G)
    (side:∀ᶠ z:ℝ×(ℝ×C) in 𝓝 ((0:ℝ),(t,y)),J z.1 z.2∈D ↔ 0<z.1)
    (b:ℝ×Ω→ℝ)(b0:b (0,(chartAt Ω y) y)=t)(bc:ContinuousAt b (0,(chartAt Ω y) y))
    (graph:let e:=chartAt Ω y;let x:ℝ×Ω:=(0,e y);let K:=fun z:(ℝ×Ω)×ℝ=>J z.1.1 (z.2,e.symm z.1.2)
        ∀ᶠ z:(ℝ×Ω)×ℝ in 𝓝 (x,t),∀q:D,q.val=K z→(q∈S↔z.2=b z.1)):
    let e:=chartAt Ω y;let h:=fun w:ℝ×C=>b (w.1,e w.2)
    (∀ᶠ w:ℝ×C in 𝓝 (0,y),0<w.1→∃q:D,q.val=J w.1 (h w,w.2) ∧ q∈S) ∧
     ∀V∈𝓝 y,∀δ>0,∀ᶠ z:M in 𝓝 p,∀q:D,q.val=z→q∈S→
         ∃r∈Ioo (0:ℝ) δ,∃y'∈V,J r (h (r,y'),y')=z:=by
  intro e h
  let z₀:=((0:ℝ),(t,y))
  have ey:y∈e.source:=mem_chart_source _ _
  let wr:=fun w:ℝ×(ℝ×C)=>((w.1,e w.2.2),w.2.1)
  have ang:Continuous (fun w:ℝ×(ℝ×C)=>w.2.2):=continuous_snd.comp continuous_snd
  have wrC:ContinuousAt wr z₀:=(continuousAt_fst.prodMk ((e.continuousAt ey).comp ang.continuousAt)).prodMk (continuousAt_fst.comp continuousAt_snd)
  have marked:∀ᶠ w:ℝ×(ℝ×C) in 𝓝 z₀,∀q:D,q.val=J w.1 w.2→(q∈S↔w.2.1=h (w.1,w.2.2)):=by
    filter_upwards [wrC.tendsto.eventually graph,ang.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds ey)] with w hh ww
    intro q eq
    apply hh q
    change q.val=J w.1 (w.2.1,e.symm (e w.2.2));rw [e.left_inv ww];exact eq
  constructor
  · have hc:ContinuousAt h ((0:ℝ),y):=by
      have src:ContinuousAt (fun w : ℝ×C => (w.1,e w.2)) ((0:ℝ),y) := continuousAt_fst.prodMk ((e.continuousAt ey).comp (f:=Prod.snd) continuousAt_snd)
      exact bc.comp (f:=fun w:ℝ×C=>(w.1,e w.2)) src
    let f:=fun w:ℝ×C=>(w.1,(h w,w.2))
    have fc:ContinuousAt f ((0:ℝ),y):=continuousAt_fst.prodMk (hc.prodMk continuousAt_snd)
    have f0:f (0,y)=z₀:=Prod.ext rfl (Prod.ext b0 rfl)
    have near:Tendsto f (𝓝 ((0:ℝ),y)) (𝓝 z₀):=f0 ▸ fc.tendsto
    filter_upwards [near.eventually marked,near.eventually side] with w hw sw
    intro pos
    let q:D:=⟨J w.1 (h w,w.2),sw.mpr pos⟩
    exact ⟨q,rfl,(hw q rfl).2 rfl⟩
  · intro V vn δ dp
    obtain ⟨G,gx,eq⟩:=room
    have ev:G z₀=p:=eq.self_of_nhds.symm.trans edge
    have pt:p∈G.target:=ev ▸ G.map_source gx
    have loc:G.symm p=z₀:=by rw [←ev,G.left_inv gx]
    have iv:Tendsto G.symm (𝓝 p) (𝓝 z₀):=loc ▸ (G.symm.continuousAt pt).tendsto
    have near:∀ᶠ w:ℝ×(ℝ×C) in 𝓝 z₀,J w.1 w.2=G w ∧ (J w.1 w.2∈D↔0<w.1) ∧ w.1<δ ∧ w.2.2∈V ∧
      ∀q:D,q.val=J w.1 w.2→(q∈S↔w.2.1=h (w.1,w.2.2)):=by
      filter_upwards [eq,side,continuousAt_fst.preimage_mem_nhds (Iio_mem_nhds dp),ang.continuousAt.preimage_mem_nhds vn,marked] with w e s hr av m
      exact ⟨e,s,hr,av,m⟩
    filter_upwards [iv.eventually near,G.open_target.mem_nhds pt] with v germ tv
    intro q qv qs
    let w:=G.symm v
    obtain ⟨e,sign,r0,aw,hx⟩:=germ
    have old:J w.1 w.2=v:=e.trans (G.right_inv tv)
    have inD:J w.1 w.2∈D:=old.symm ▸ (qv ▸ q.property)
    have tall:w.2.1=h (w.1,w.2.2):=(hx q (qv.trans old.symm)).1 qs
    exact ⟨w.1,⟨sign.mp inD,r0⟩,w.2.2,aw,by rw [←tall];exact old⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_entire_exterior_germ_of_the_old_cut_at_one_finite_gaussian_mark_is_covered_by_the_unique_native_clock_root_on_each_arbitrarily_thin_positive_radial_and_angular_window
