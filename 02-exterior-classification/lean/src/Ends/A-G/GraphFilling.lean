import C30RSeatEndsSheetDomain
open Set Filter Function Topology
namespace EMClassification.C30RSeatEnds
noncomputable section

/-- Full strictly ordered clock readings preclude endpoints of a swept fibre,
without presuming monotonicity in the stationary parameter. This version
uses only the actually returned graph and clock witnesses, so no different
choice of time-reading family enters a later product construction. -/
theorem true_joint_time_graphs_with_a_filled_strict_fibre_time_have_junctionwise_open_ranges
    {C:Type*}[TopologicalSpace C](h:ℝ→C→ℝ)(hc:Continuous (fun z:ℝ×C=>h z.1 z.2))(U:ℝ×C→ℝ)
    (strict:∀y,StrictMonoOn (fun r:ℝ=>U (r,y)) (range (fun t=>h t y)))
    (full:∀y,Surjective (fun t=>U (h t y,y))):
    IsOpen {w:ℝ×C|∃t:ℝ,h t w.2=w.1}:=by
  have interval(y:C):OrdConnected (range (fun t=>h t y)):=(isPreconnected_range (hc.comp (continuous_id.prodMk continuous_const))).ordConnected
  have fixed(s:ℝ):Continuous (fun v:ℝ×C=>h s v.2):=hc.comp (continuous_const.prodMk continuous_snd)
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨r,y⟩ ⟨s,orig⟩
  obtain ⟨l,low⟩:=full y (U (r,y)-1)
  obtain ⟨b,high⟩:=full y (U (r,y)+1)
  have rin:r∈range (fun t=>h t y):=⟨s,orig⟩
  have lr:h l y<r:=by
    by_contra! z
    have v:U (r,y)≤U (h l y,y):=(strict y).monotoneOn rin (mem_range_self l) z
    linarith
  have br:r<h b y:=by
    by_contra! z
    have v:U (h b y,y)≤U (r,y):=(strict y).monotoneOn (mem_range_self b) rin z
    linarith
  have ol:IsOpen {w:ℝ×C|h l w.2<w.1}:=isOpen_lt (fixed _) continuous_fst
  have ob:IsOpen {w:ℝ×C|w.1<h b w.2}:=isOpen_lt continuous_fst (fixed _)
  filter_upwards [ol.mem_nhds lr,ob.mem_nhds br] with w v₁ v₂
  exact (interval w.2).out (show h l w.2∈range (fun t=>h t w.2) from mem_range_self l)
    (show h b w.2∈range (fun t=>h t w.2) from mem_range_self b) ⟨le_of_lt v₁,le_of_lt v₂⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.true_joint_time_graphs_with_a_filled_strict_fibre_time_have_junctionwise_open_ranges
