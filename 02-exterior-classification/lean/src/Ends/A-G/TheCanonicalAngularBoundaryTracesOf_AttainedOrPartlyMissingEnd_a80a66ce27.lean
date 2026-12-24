import C30RSeatEndsTheThreeTrueCanonicalADMPotentialTracesGlueAcrossEveryActualFullOrPartlyMissingAngularRoomByApproachingTheIdenticalPositiveDiagonalWithoutCreatingTheMissingVertex
import C30RTod5TheOriginalMixedClockPreservesItsOwnCapAngularMetricAtAllTimesInTheExactRegisteredPhysicalRimR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology TopologicalSpace ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V₃" => (ℝ×ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "VC" => 𝓘(ℝ,V₃)
variable {M S C K I:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][TopologicalSpace K]

/-- There is no angle-change price to assume in using the three real
limiting potentials on the physical cap. They are smooth in the very
charted space used by the clock-zero stationary product of this end. -/
theorem the_full_or_partly_missing_original_canonical_ADM_traces_are_smooth_on_the_identical_physical_terminal_clock_and_read_the_same_actual_diagonal_limit
    {H:ClassificationInput (M:=M) (S:=S)}{t:ℝ}(adm N:RestActualOriginalPhysicalEndReceipt H t)
    {book:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) I}{i:I}
    (W:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=C) book i)
    (l:ℝ)(late:W.cut≤l)(mark:C≃ₜK)(G:Ω×K→M)(κ:ℝ)(A:∀j:K,OriginalCountedPhysicalRindlerPatch H G κ j)
    (B:∀j,OriginalLiteralSignedRindlerPotentialRoom adm (A j))
    (event:∀s>l,∀y:C,(N.product (0,W.chart.symm (s,y))).val=G ((Real.exp (-s),Real.exp (-s)),mark y)):
    letI:ChartedSpace Ω C:=W.charted
    ∃tr:C→V₃,ContMDiff PC VC ∞ tr ∧
      (∀y,Tendsto (fun r:ℝ=>let p:=G ((r,r),mark y);(adm.electric p,adm.magnetic p,adm.twist p))
        (𝓝[>] (0:ℝ)) (𝓝 (tr y))) ∧ ∀j,∀y:C,mark y∈(B j).near→let q:=c30rTod5LiftArmScreen ((A j).θ (mark y))
        tr y=((B j).E₀ q,(B j).B₀ q,(B j).Ψ₀ q):=by
  letI:ChartedSpace Ω C:=W.charted
  letI:IsManifold PC ∞ C:=W.manifold
  obtain ⟨f,lim,trace,sc⟩:=the_three_canonical_potentials_have_one_identical_smooth_angular_trace_on_all_original_mixed_rooms_before_or_after_attainment_of_their_zero_vertex adm A B
  refine ⟨f∘mark,?_,fun y=>lim _,fun j y h=>trace _ _ h⟩
  intro y
  let k:=mark y
  let θ:=c30rTod5RindlerOnTheSameOriginalAngle mark (A k).θ
  let V:=mark ⁻¹' (A k).near
  let U:=mark ⁻¹' (B k).near
  have vo:IsOpen V:=(A k).open_near.preimage mark.continuous
  have uo:IsOpen U:=(B k).open_near.preimage mark.continuous
  have vy:y∈V:=(A k).center
  have uy:y∈U:=(B k).center
  have reads:=c30rTod5_the_real_clock_zero_registration_makes_each_mixed_rindler_receiving_angle_smooth_at_every_label_it_reads
    N W.chart W.low l (W.deep.le.trans late) W.target W.smooth mark G κ (A k) event
  have hs:ContMDiffAt PC PC ∞ θ y:=reads.2.1.contMDiffAt (vo.mem_nhds vy)
  have o:IsOpen ((A k).θ '' (B k).near):=(A k).θ.isOpen_image_of_subset_source (B k).open_near (B k).θsource
  have inO:θ y∈(A k).θ '' (B k).near:=⟨mark y,uy,rfl⟩
  have fs:ContMDiffAt PC VC ∞ (f∘(A k).θ.symm) (θ y):=((sc k).contDiffAt (o.mem_nhds inO)).contMDiffAt
  have eqv:(f∘mark:C→V₃)=ᶠ[𝓝 y] ((f∘(A k).θ.symm)∘θ):=by
    filter_upwards [uo.mem_nhds uy] with w hw
    change f (mark w)=f ((A k).θ.symm ((A k).θ (mark w)))
    rw [(A k).θ.left_inv ((B k).θsource hw)]
  exact (fs.comp y hs).congr_of_eventuallyEq eqv

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_full_or_partly_missing_original_canonical_ADM_traces_are_smooth_on_the_identical_physical_terminal_clock_and_read_the_same_actual_diagonal_limit
