import C30RTod5OneEarlyActualCausalClockContainsAnyFixedOriginalCompactBeforeAllTheCofinalSharpFillingChoicesR2

namespace EMClassification.Tod4
open Set Filter Function Topology
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}
variable {I:Type v}[Finite I]{Y:I→Type u}[∀i,TopologicalSpace (Y i)]
local notation "Q" => C30RBase H
local notation "Idx" => Option I
local notation "Ω" => (ℝ×ℝ)

/-- In the zero-parameter exhaustion it is the actual comparison core,
not merely the later artificial clipping surface, that has to exhaust the
old orbit space. Pick its marked depths beyond all physical measurement
floors and any preassigned compact. Only afterwards use a later actual
filled double; its entire old page contains the earlier comparison core
strictly before any switch. -/
theorem c30rTod5_one_true_comparison_cut_of_the_original_clock_book_can_pass_all_measurement_depths_and_every_fixed_compact_before_choosing_the_later_actual_filling
    (C:ActualGraphNativeLogClockCollars Q Idx)
    (B:letI:=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y):
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fintype Idx:=Fintype.ofFinite _
    ∀(m:Idx→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
      (domains:C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C B m L)
      (floor:Idx→ℝ)(K₀:Set Q)(Kc:IsCompact K₀),
    let b:=fun (n:ℕ) (i:Idx)=>max (C.start i) (max (B.base i) (m i))+(n:ℝ)+1
    let c:=fun (n:ℕ) (i:Idx)=>b n i+1+Real.log 8+1
    ∃(n₀:ℕ)(φ:Idx→ℝ→ℝ)
      (X:C30RTod5SamePhysicalCutRadius B.log (c n₀) φ),
    (∀i,m i<c n₀ i ∧ floor i<c n₀ i) ∧
    (∀i,C.start i≤c n₀ i ∧ B.base i<c n₀ i) ∧ K₀⊆c30rTod5SameOriginalCut B.log (c n₀) ∧
    ∀ᶠ n in atTop,(∀i,c n₀ i<b n i) ∧
      ∃ O:Set Q,IsOpen O ∧ c30rTod5SameOriginalCut B.log (c n₀)⊆O ∧
        O⊆c30rTod5SameOriginalCut B.log (c n) ∧
        ∀q∈O,∀i,q∈(B.log i).source→(B.log i q).1<b n i:=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:Fintype Idx:=Fintype.ofFinite _
  intro m L domains floor K₀ Kc b c
  have allFloor:∀ᶠ n:ℕ in atTop,∀i:Idx,max (m i) (floor i)<c n i:=by
    rw [eventually_all]
    intro i
    obtain ⟨j,h⟩:=exists_nat_gt (max (m i) (floor i)-max (C.start i) (max (B.base i) (m i))-(3+Real.log 8))
    filter_upwards [eventually_ge_atTop j] with n jn
    have leN:(j:ℝ)≤(n:ℝ):=by exact_mod_cast jn
    dsimp only [b,c]
    linarith only [h,leN]
  obtain ⟨n₀,all,early,_,Kearly,earlyCut,_⟩:=(allFloor.and (domains.2 K₀ Kc)).exists
  obtain ⟨φ,_,_,X,_,_,data⟩:=domains.1 n₀
  let K:=c30rTod5SameOriginalCut B.log (c n₀)
  have compact:IsCompact K:=X.compactCut
  have late:∀ᶠ n:ℕ in atTop,∀i:Idx,c n₀ i<b n i:=by
    rw [eventually_all]
    intro i
    obtain ⟨j,h⟩:=exists_nat_gt (c n₀ i-max (C.start i) (max (B.base i) (m i))-1)
    filter_upwards [eventually_ge_atTop j] with n jn
    have leN:(j:ℝ)≤(n:ℝ):=by exact_mod_cast jn
    change c n₀ i<max (C.start i) (max (B.base i) (m i))+(n:ℝ)+1
    linarith only [h,leN]
  have before(i:Idx):b n₀ i<c n₀ i:=by
    have log8:0≤Real.log (8:ℝ):=Real.log_nonneg (by norm_num)
    change b n₀ i<b n₀ i+1+Real.log (8:ℝ)+1
    linarith only [log8]
  exact ⟨n₀,φ,X,fun i=>⟨(le_max_left _ _).trans_lt (all i),(le_max_right _ _).trans_lt (all i)⟩,
    fun i=>⟨(data.1 i).1.trans (before i).le,(data.1 i).2.2.trans (before i)⟩,
    Kearly.trans earlyCut,late.and (domains.2 K compact)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_true_comparison_cut_of_the_original_clock_book_can_pass_all_measurement_depths_and_every_fixed_compact_before_choosing_the_later_actual_filling
