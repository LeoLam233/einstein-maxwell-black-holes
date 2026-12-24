import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_FRAME_FINITE_CHART_OFFSET
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section
/-- The physical tube estimate needs one written chart for the *whole*
radial segment, not a different member indexed by the radial variable. -/
theorem horizon_actual_fixed_mark_chooses_one_of_finitely_many_original_charts_before_all_offsets_and_derivative_bounds
    {P E:Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P] [NormedAddCommGroup E]
    (Q:P→E×P→ℝ) (R:P→E×P→Prop)
    (h:∀ x:P,∃ K:ℝ,0≤K ∧ ∀ᶠ z:E×P in 𝓝 (0,x),R x z ∧ |Q x z|≤K) :
    ∃ I:Finset P,∃ δ C:ℝ,0<δ ∧ 0≤C ∧ ∀ y:P,∃ x∈I,∀ b:E,‖b‖<δ → R x (b,y) ∧ |Q x (b,y)|≤C := by
  classical
  choose K hK hR using h
  have rect (x:P):∃ r:ℝ,0<r ∧ ∃ U:Set P,IsOpen U ∧ x∈U ∧
      ∀ y∈U,∀ b:E,‖b‖<r → R x (b,y) ∧ |Q x (b,y)|≤K x:=by
    obtain ⟨A,hA,T,hT,hAT⟩:= mem_nhds_prod_iff.mp (hR x)
    obtain ⟨r,hr,hb⟩:=Metric.mem_nhds_iff.mp hA
    refine ⟨r,hr,interior T,isOpen_interior,mem_interior_iff_mem_nhds.mpr hT,?_⟩
    intro y hy b hbr
    have hbt:b∈ball (0:E) r:=by simpa only [Metric.mem_ball,dist_zero_right] using hbr
    exact hAT ⟨hb hbt,interior_subset hy⟩
  choose r hr U hU hx hRect using rect
  have hCover:(univ:Set P)⊆⋃ x:P,U x:=fun x _ => mem_iUnion.mpr ⟨x,hx x⟩
  obtain ⟨I,hI⟩:=isCompact_univ.elim_finite_subcover U hU hCover
  have hm(y:P):∃ x∈I,y∈U x:=by
    obtain ⟨x,hx'⟩:=mem_iUnion.mp (hI (mem_univ y))
    obtain ⟨hi,hy⟩:=mem_iUnion.mp hx'
    exact ⟨x,hi,hy⟩
  have hNE:I.Nonempty:=by
    obtain ⟨x,hx',_⟩:=hm (Classical.choice (inferInstance:Nonempty P))
    exact ⟨x,hx'⟩
  let δ:=I.inf' hNE r
  let C:=I.sup' hNE K
  have hδ:0<δ:=(Finset.lt_inf'_iff _).mpr (fun x _ => hr x)
  obtain ⟨u,hu⟩:=hNE
  have hC:0≤C:=(hK u).trans (Finset.le_sup' K hu)
  refine ⟨I,δ,C,hδ,hC,?_⟩
  intro y
  obtain ⟨x,hx',hy⟩:=hm y
  refine ⟨x,hx',?_⟩
  intro b hb
  have h:=hRect x y hy b (hb.trans_le (Finset.inf'_le r hx'))
  exact ⟨h.1,h.2.trans (Finset.le_sup' K hx')⟩
end
end EMClassification
#print axioms EMClassification.horizon_actual_fixed_mark_chooses_one_of_finitely_many_original_charts_before_all_offsets_and_derivative_bounds
