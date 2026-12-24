import C30RTod5OneActualComparisonCutOfTheSamePhysicalRosterCanEncloseAnyOriginalCompactAndStayStrictlyBeforeEveryLateInstalledSwitch

namespace EMClassification.Tod4
open Set Filter Function Topology
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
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
local notation "Ang" => (C30RTod5SharpRimAngle Y)

/-- A true comparison cut must itself pass all the physical end radii,
not merely lie inside a later artificial truncation. The one cut keeps
every angular point on each of its own spheres, its globally closed
depth tails, and an open strictly retained room in all later fills. -/
theorem c30rTod5_the_same_actual_comparison_core_meets_the_outer_radius_and_all_inner_radius_thresholds_before_selecting_its_late_filled_double
    (C:ActualGraphNativeLogClockCollars Q Idx)
    (B:letI:=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y):
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fintype Idx:=Fintype.ofFinite _
    ∀(rooms:∀i,(C.room i:Set Q)=(B.log i).source)
     (reads:∀i,C.depth i=fun q=>(B.log i q).1)
     (m:Idx→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
      (domains:C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C B m L)
      (floor:Idx→ℝ)(K₀:Set Q)(Kc:IsCompact K₀)
      (R₀:ℝ)(Rpos:0<R₀)(r₀:I→ℝ)(rpos:∀i,0<r₀ i),
    let b:=fun (n:ℕ)(i:Idx)=>max (C.start i) (max (B.base i) (m i))+(n:ℝ)+1
    let c:=fun (n:ℕ)(i:Idx)=>b n i+1+Real.log 8+1
    ∃(n₀:ℕ)(φ:Idx→ℝ→ℝ)
      (X:C30RTod5SamePhysicalCutRadius B.log (c n₀) φ),
    let K:=c30rTod5SameOriginalCut B.log (c n₀)
    K₀⊆K ∧ (∀i,m i<c n₀ i ∧ floor i<c n₀ i) ∧
    R₀<Real.exp (c n₀ none) ∧ (∀i:I,Real.exp (-(c n₀ (some i)))<r₀ i) ∧
    Pairwise (Disjoint on (fun i=>(B.log i).source)) ∧
    (∀i,IsClosed {q:Q|q∈(B.log i).source∧c n₀ i≤(B.log i q).1}) ∧
    (∀i (y:Ang i),(c n₀ i,y)∈(B.log i).target ∧
      (B.log i).symm (c n₀ i,y)∈K ∧
      (B.log i) ((B.log i).symm (c n₀ i,y))=(c n₀ i,y)) ∧
    ∀ᶠ n in atTop,(∀i,c n₀ i<b n i) ∧
      ∃ O:Set Q,IsOpen O ∧ K⊆O ∧
        O⊆c30rTod5SameOriginalCut B.log (c n) ∧
        ∀q∈O,∀i,q∈(B.log i).source→(B.log i q).1<b n i:=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:Fintype Idx:=Fintype.ofFinite _
  intro rooms reads m L domains floor K₀ Kc R₀ Rpos r₀ rpos b c
  let radiusFloor:Idx→ℝ:=fun i=>i.elim (Real.log R₀) (fun i=> -Real.log (r₀ i))
  obtain ⟨n₀,φ,X,early,head,Kinside,late⟩:=
    c30rTod5_one_true_comparison_cut_of_the_original_clock_book_can_pass_all_measurement_depths_and_every_fixed_compact_before_choosing_the_later_actual_filling
      C B m L domains (fun i=>max (floor i) (radiusFloor i)) K₀ Kc
  let K:=c30rTod5SameOriginalCut B.log (c n₀)
  have sep:Pairwise (Disjoint on (fun i=>(B.log i).source)):=by
    intro i j ij
    change Disjoint (B.log i).source (B.log j).source
    rw [←rooms i,←rooms j]
    exact C.separate i j ij
  have high(i:Idx):IsClosed {q:Q|q∈(B.log i).source∧c n₀ i≤(B.log i q).1}:=by
    change IsClosed ((B.log i).source∩ (fun q=>(B.log i q).1) ⁻¹' Ici (c n₀ i))
    rw [←rooms i,←reads i]
    exact C.closedHigh i (c n₀ i) (head i).1
  have outside:R₀<Real.exp (c n₀ none):=by
    have e:Real.log R₀<c n₀ none:=(le_max_right _ _).trans_lt (early none).2
    simpa only [Real.exp_log Rpos] using Real.exp_lt_exp.mpr e
  have inside(i:I):Real.exp (-(c n₀ (some i)))<r₀ i:=by
    have e:-Real.log (r₀ i)<c n₀ (some i):=(le_max_right _ _).trans_lt (early (some i)).2
    have ne:-(c n₀ (some i))<Real.log (r₀ i):=by linarith only [e]
    simpa only [Real.exp_log (rpos i)] using Real.exp_lt_exp.mpr ne
  refine ⟨n₀,φ,X,Kinside,fun i=>⟨(early i).1,(le_max_left _ _).trans_lt (early i).2⟩,
    outside,inside,sep,high,?_,late⟩
  intro i y
  let q:Q:=(B.log i).symm (c n₀ i,y)
  have hy:(c n₀ i,y)∈(B.log i).target:=by
    rw [B.target i]
    exact ⟨(head i).2,mem_univ _⟩
  have mem:q∈(B.log i).source:=(B.log i).map_target hy
  have same:B.log i q=(c n₀ i,y):=(B.log i).right_inv hy
  refine ⟨hy,?_,same⟩
  change q∉⋃j,{q:Q|q∈(B.log j).source∧c n₀ j<(B.log j q).1}
  intro bad
  obtain ⟨j,jmem,gt⟩:=mem_iUnion.mp bad
  by_cases ji:j=i
  · subst j
    rw [same] at gt
    exact (lt_irrefl _ gt)
  · exact Set.disjoint_left.mp (sep ji) jmem mem

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_comparison_core_meets_the_outer_radius_and_all_inner_radius_thresholds_before_selecting_its_late_filled_double
