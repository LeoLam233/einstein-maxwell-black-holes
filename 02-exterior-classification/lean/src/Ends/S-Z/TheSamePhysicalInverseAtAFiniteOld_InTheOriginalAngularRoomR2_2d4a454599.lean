import C30RSeatEndsTheTransverseOriginalFiniteCutRecutInTheActualAffineNormalExponentialUsesItsOwnInvariantProductABAsSmoothInwardCoordinateAndPreservesEveryOriginalAngularLabelR3
open Set Filter Function Topology
open scoped Topology
namespace EMClassification.C30RSeatEnds
noncomputable section
/-- The inverse takes each *actual* nearby section event back to its own
product radius and angular point. Conversely every positive parameter
close to the finite orbit gives such an event.  No regularity of the
angular recut of the orbit projection is assumed. -/
theorem the_physical_inverse_and_the_true_finite_product_chart_exhaust_all_old_section_events_in_arbitrarily_thin_original_positive_angular_windows_and_realize_every_positive_product_radius
    {M C:Type*}[TopologicalSpace M][TopologicalSpace C](D:Set M)(G:Set D)(p:M)(u:C)(a t:ℝ)
    (K:(ℝ×C)×ℝ→M)(L:M→(ℝ×C)×ℝ)
    (old:Tendsto L (𝓝 p) (𝓝 (((0:ℝ),u),t)))(rec:∀ᶠ z in 𝓝 p,K (L z)=z)
    (signed:∀ᶠ w:(ℝ×C)×ℝ in 𝓝 (((0:ℝ),u),t),K w∈D↔0<w.1.1)
    (f b:(ℝ×C)×ℝ→(ℝ×C)×ℝ)
    (fc:Tendsto f (𝓝 (((0:ℝ),u),a)) (𝓝 (((0:ℝ),u),t)))
    (bc:Tendsto b (𝓝 (((0:ℝ),u),t)) (𝓝 (((0:ℝ),u),a)))
    (right:(f∘b)=ᶠ[𝓝 (((0:ℝ),u),t)] id)
    (positive:∀ᶠ w:(ℝ×C)×ℝ in 𝓝 (((0:ℝ),u),a),0<(f w).1.1↔0<w.1.1)
    (h:ℝ×C→ℝ)(hs:ContinuousAt h (0,u))(hit:h (0,u)=a)
    (root:∀ᶠ w:(ℝ×C)×ℝ in 𝓝 (((0:ℝ),u),a),∀q:D,q.val=K (f w)→(q∈G↔w.2=h w.1)):
    let Y:=fun w:ℝ×C=>K (f (w,h w))
    (∀ᶠ w in 𝓝 ((0:ℝ),u),0<w.1→∃q:D,q.val=Y w ∧ q∈G) ∧
    ∀U∈𝓝 u,∀δ>0,∀ᶠ z in 𝓝 p,∀q:D,q.val=z→q∈G→∃r∈Ioo (0:ℝ) δ,∃y∈U,Y (r,y)=z:=by
  intro Y
  let x:ℝ×C:=(0,u)
  let X:=fun w:ℝ×C=>(w,h w)
  have at0:X x=(x,a):=Prod.ext rfl hit
  have ct:ContinuousAt X x:=continuousAt_id.prodMk hs
  have xt:Tendsto X (𝓝 x) (𝓝 (x,a)):=at0 ▸ ct.tendsto
  have genuine:∀ᶠ w:(ℝ×C)×ℝ in 𝓝 (x,a),K (f w)∈D↔0<w.1.1:=by
    filter_upwards [fc.eventually signed,positive] with w v sign;exact v.trans sign
  constructor
  · filter_upwards [xt.eventually genuine,xt.eventually root] with w side told
    intro rad
    let q:D:=⟨K (f (X w)),side.mpr rad⟩
    exact ⟨q,rfl,(told q rfl).mpr rfl⟩
  · intro U un δ dp
    let B:=b ∘ L
    have bt:Tendsto B (𝓝 p) (𝓝 (x,a)):=bc.comp old
    have recover:∀ᶠ z in 𝓝 p,K (f (B z))=z:=by
      filter_upwards [old.eventually right,rec] with m left eq
      exact (congrArg K left).trans eq
    have ang:Continuous (fun w:(ℝ×C)×ℝ=>w.1.2):=continuous_snd.comp continuous_fst
    have rad:Continuous (fun w:(ℝ×C)×ℝ=>w.1.1):=continuous_fst.comp continuous_fst
    have wide:∀ᶠ w:(ℝ×C)×ℝ in 𝓝 (x,a),w.1.2∈U ∧ w.1.1<δ:=by
      filter_upwards [ang.continuousAt.preimage_mem_nhds un,rad.continuousAt.preimage_mem_nhds (Iio_mem_nhds dp)] with w au r;exact ⟨au,r⟩
    filter_upwards [bt.eventually genuine,bt.eventually root,bt.eventually wide,recover] with m sign read limits back
    intro q hm qg
    have xd:K (f (B m))∈D:=back.symm ▸ (hm ▸ q.property)
    have ht:(B m).2=h (B m).1:=(read q (hm.trans back.symm)).mp qg
    refine ⟨(B m).1.1,⟨sign.mp xd,limits.2⟩,(B m).1.2,limits.1,?_⟩
    change K (f ((B m).1,h (B m).1))=m
    rw [←ht];exact back
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_physical_inverse_and_the_true_finite_product_chart_exhaust_all_old_section_events_in_arbitrarily_thin_original_positive_angular_windows_and_realize_every_positive_product_radius
