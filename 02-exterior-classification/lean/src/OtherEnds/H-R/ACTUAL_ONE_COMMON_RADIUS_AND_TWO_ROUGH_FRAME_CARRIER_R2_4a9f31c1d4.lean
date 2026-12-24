import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_FRAME_FINITE_CHART_OFFSET
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- The three constants and the finite choice of original charts are genuine
simultaneous outputs. In each chosen chart all unit directions have to obey
the same bounds, not a different chart chosen after seeing the direction.
R retains the actual displaced source, endpoint, and differential identity. -/
theorem horizon_actual_rough_compact_frame_carrier_has_one_common_offset_and_two_sided_price_in_finitely_many_genuine_charts
    {P A E:Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    [NormedAddCommGroup A] [NormedAddCommGroup E]
    (Q:P→A×P→E→ℝ) (R:P→A×P→Prop)
    (h:∀ x:P,∃ a C:ℝ,0<a ∧ 0<C ∧ ∀ᶠ z:A×P in 𝓝 (0,x),R x z ∧
      ∀ v:E,‖v‖=1 → a≤Q x z v ∧ Q x z v≤C) :
    ∃ I:Finset P,∃ δ a C:ℝ,0<δ ∧ 0<a ∧ 0<C ∧ ∀ b:A,‖b‖<δ → ∀ y:P,∃ x∈I,
      R x (b,y) ∧ ∀ v:E,‖v‖=1 → a≤Q x (b,y) v ∧ Q x (b,y) v≤C := by
  classical
  choose a C ha hC hLocal using h
  let U:=fun x:P => interior {z:A×P | R x z ∧ ∀ v:E,‖v‖=1 → a x≤Q x z v ∧ Q x z v≤C x}
  have h0 (x:P) : ((0:A),x)∈U x:=mem_interior_iff_mem_nhds.mpr (hLocal x)
  obtain ⟨I,δ,hδ,hAll⟩:=horizon_compact_frame_finite_chart_common_offset U (fun _ => isOpen_interior) (fun x => ⟨x,h0 x⟩)
  have hI:I.Nonempty:=by
    obtain ⟨x,hx,_⟩:=hAll (0:A) (by simpa only [norm_zero] using hδ) (Classical.choice (inferInstance:Nonempty P))
    exact ⟨x,hx⟩
  let lo:=I.inf' hI a
  let hi:=I.sup' hI C
  have hLo:0<lo:=(Finset.lt_inf'_iff _).mpr (fun x _ => ha x)
  obtain ⟨x₀,hx₀⟩:=hI
  have hHi:0<hi:=(hC x₀).trans_le (Finset.le_sup' C hx₀)
  refine ⟨I,δ,lo,hi,hδ,hLo,hHi,?_⟩
  intro b hb y
  obtain ⟨x,hx,hxy⟩:=hAll b hb y
  let T:Set (A×P):={z | R x z ∧ ∀ v:E,‖v‖=1 → a x≤Q x z v ∧ Q x z v≤C x}
  have hSub:interior T⊆T:=interior_subset
  have hQ:R x (b,y) ∧ ∀ v:E,‖v‖=1 → a x≤Q x (b,y) v ∧ Q x (b,y) v≤C x:=hSub hxy
  refine ⟨x,hx,hQ.1,?_⟩
  intro v hv
  exact ⟨(Finset.inf'_le a hx).trans (hQ.2 v hv).1,((hQ.2 v hv).2).trans (Finset.le_sup' C hx)⟩

end
end EMClassification
#print axioms EMClassification.horizon_actual_rough_compact_frame_carrier_has_one_common_offset_and_two_sided_price_in_finitely_many_genuine_charts
