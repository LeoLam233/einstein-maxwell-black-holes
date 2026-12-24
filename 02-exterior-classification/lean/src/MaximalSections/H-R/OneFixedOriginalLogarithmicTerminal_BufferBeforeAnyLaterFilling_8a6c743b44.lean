import C30RTod5EveryFixedTrueOldRimAndItsBufferAreCoveredByOneFiniteCollectionOfOriginalReceivingCentersAndCompactLargerNativeRoomsR2

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

/-- The logarithmic wall is placed on the original product end,
before selecting any later double. The identical true angle
persists across the whole compact wall and a fixed larger room. -/
theorem c30rTod5_one_true_deep_logarithmic_rim_has_the_required_compact_two_edge_comparison_slab_and_one_fixed_open_buffer
    {Q Y:Type*}[TopologicalSpace Q][TopologicalSpace Y][CompactSpace Y]
    (e:OpenPartialHomeomorph Q (ℝ×Y))(a R:ℝ)(Rp:1<R)
    (tail:∀s>a,∀y:Y,(s,y)∈e.target):
    ∃s₀:ℝ, a<s₀-(R+2) ∧
      let ℓ:=fun q:Q=>(e q).1-s₀
      let K:={q:Q|q∈e.source ∧ |ℓ q|≤R}
      let V:={q:Q|q∈e.source ∧ |ℓ q|<R+1}
      let K₂:={q:Q|q∈e.source ∧ |ℓ q|≤R+1}
      IsCompact K ∧ IsOpen V ∧ K⊆V ∧ IsCompact K₂ ∧
      V⊆K₂ ∧ (∀q∈K₂,a<(e q).1) ∧
      (∀x∈K\interior K,R≤|ℓ x|) ∧
      ∀y:Y,(s₀,y)∈e.target ∧ e.symm (s₀,y)∈interior K ∧ ℓ (e.symm (s₀,y))=0:=by
  let s₀:=a+R+3
  have high:a<s₀-(R+2):=by dsimp only [s₀];linarith
  refine ⟨s₀,high,?_⟩
  intro ℓ K V K₂
  have compact(r:ℝ)(rL:r≤R+1):IsCompact {q:Q|q∈e.source ∧ |ℓ q|≤r}:=by
    let L:Set (ℝ×Y):=Icc (s₀-r) (s₀+r)×ˢuniv
    have lt:L⊆e.target:=by
      intro w hw
      apply tail w.1 (lt_of_lt_of_le high ?_) w.2
      have hw₁:s₀-r≤w.1:=hw.1.1
      linarith only [rL,hw₁]
    have cross:IsCompact L:=isCompact_Icc.prod isCompact_univ
    have eq:e.symm '' L={q:Q|q∈e.source ∧ |ℓ q|≤r}:=by
      ext q
      constructor
      · rintro ⟨w,W,rfl⟩
        have w₁:w.1∈Icc (s₀-r) (s₀+r):=W.1
        refine ⟨e.map_target (lt W),abs_le.mpr ?_⟩
        change -(r:ℝ)≤(e (e.symm w)).1-s₀ ∧ (e (e.symm w)).1-s₀≤r
        rw [e.right_inv (lt W)]
        exact ⟨by linarith only [w₁.1],by linarith only [w₁.2]⟩
      · rintro ⟨qs,qr⟩
        have qr':-r≤(e q).1-s₀ ∧ (e q).1-s₀≤r:=abs_le.mp qr
        exact ⟨e q,⟨⟨by linarith only [qr'.1],by linarith only [qr'.2]⟩,mem_univ _⟩,e.left_inv qs⟩
    rw [←eq]
    exact cross.image_of_continuousOn (e.continuousOn_symm.mono lt)
  have openSide(r:ℝ):IsOpen {q:Q|q∈e.source ∧ |ℓ q|<r}:=by
    let f:ℝ×Y→ℝ:=fun w=>|w.1-s₀|
    have fC:Continuous f:=(continuous_fst.sub continuous_const).abs
    have S:=e.continuousOn.isOpen_inter_preimage e.open_source (isOpen_lt fC continuous_const : IsOpen (f ⁻¹' Iio r))
    exact S
  have o:V⊆K₂:=fun _ hx=>⟨hx.1,hx.2.le⟩
  have before:∀q∈K₂,a<(e q).1:=by
    intro q hq
    have h:-(R+1)≤(e q).1-s₀:=(abs_le.mp hq.2).1
    linarith only [high,h]
  have inside(x:Q)(xs:x∈e.source)(r:|ℓ x|<R):x∈interior K:=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset ((openSide R).mem_nhds ⟨xs,r⟩) (fun _ h=>⟨h.1,h.2.le⟩))
  refine ⟨compact R (le_add_of_nonneg_right zero_le_one),openSide (R+1),?_,
    compact (R+1) le_rfl,o,before,?_,?_⟩
  · exact fun _ hx=>⟨hx.1,hx.2.trans_lt (lt_add_one R)⟩
  · intro x hx
    exact le_of_not_gt (fun h=>hx.2 (inside x hx.1.1 h))
  · intro y
    have yt:(s₀,y)∈e.target:=tail s₀ (by dsimp only [s₀];linarith only [Rp]) y
    have zero:ℓ (e.symm (s₀,y))=0:=by
      change (e (e.symm (s₀,y))).1-s₀=0
      rw [e.right_inv yt,sub_self]
    exact ⟨yt,inside _ (e.map_target yt) (by rw [zero,abs_zero];linarith only [Rp]),zero⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_true_deep_logarithmic_rim_has_the_required_compact_two_edge_comparison_slab_and_one_fixed_open_buffer
