import C30RSeatEndsEachOriginalFullOrPartlyMissingMixedEndOwnsItsThreeLiteralSmoothSignedPotentialsAndTheirSharpQuadraticRindlerPricesOnItsActualAngularFootR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology TopologicalSpace ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V₃" => (ℝ×ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

/-- A common one-sided approach is all that is needed to identify the
three scalar traces, even when the centre of the completed two-normal
chart is not an original event. The resulting angular functions in all
rooms refer to the actual same physical ADM potentials. -/
theorem the_three_canonical_potentials_have_one_identical_smooth_angular_trace_on_all_original_mixed_rooms_before_or_after_attainment_of_their_zero_vertex
    {H:ClassificationInput (M:=M) (S:=S)}{t:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H t)
    {G:Ω×C→M}{κ:ℝ}(A:∀i:C,OriginalCountedPhysicalRindlerPatch H G κ i)
    (B:∀i,OriginalLiteralSignedRindlerPotentialRoom adm (A i)):
    ∃tr:C→V₃,
      (∀y,Tendsto (fun r:ℝ=>let x:=G ((r,r),y);(adm.electric x,adm.magnetic x,adm.twist x))
        (𝓝[>] (0:ℝ)) (𝓝 (tr y))) ∧
      (∀i,∀y∈(B i).near,let q:=c30rTod5LiftArmScreen ((A i).θ y)
        tr y=((B i).E₀ q,(B i).B₀ q,(B i).Ψ₀ q)) ∧
      ∀i,ContDiffOn ℝ ∞ (tr ∘ (A i).θ.symm) ((A i).θ '' (B i).near):=by
  classical
  let axis:Ω→E:=c30rTod5LiftArmScreen
  have axisS:ContDiff ℝ ∞ axis:=by
    change ContDiff ℝ ∞ (fun y:Ω=>y.1 • eAxis 2 + y.2 • eAxis 3)
    exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)
  let triple:=fun (i:C)(x:E)=>((B i).E₀ x,(B i).B₀ x,(B i).Ψ₀ x)
  have ts(i:C):ContDiffOn ℝ ∞ (triple i) (B i).O:=
    (B i).smooth.1.prodMk ((B i).smooth.2.1.prodMk (B i).smooth.2.2)
  let diagonal:=fun (y:C)(r:ℝ)=>let x:=G ((r,r),y);(adm.electric x,adm.magnetic x,adm.twist x)
  have limit(i y:C)(hy:y∈(B i).near):
      Tendsto (diagonal y) (𝓝[>] (0:ℝ)) (𝓝 (triple i (axis ((A i).θ y)))):=by
    let f:=axis ((A i).θ y)
    let P:=fun r:ℝ=>f+r • (eAxis 0+eAxis 1)
    have k:f∈(B i).K:=(B i).live y hy
    have fo:f∈(B i).O:=(B i).contains k
    have pc:Continuous P:=continuous_const.add (continuous_id.smul continuous_const)
    have p0:P 0=f:=by simp [P]
    have tend:Tendsto P (𝓝[>] (0:ℝ)) (𝓝 f):=p0 ▸ pc.continuousAt.continuousWithinAt.tendsto
    have eqv:(triple i ∘ P) =ᶠ[𝓝[>] (0:ℝ)] diagonal y:=by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (B i).pos)] with r hr hrd
      have rp:0<r:=hr
      have live:P r∈(B i).O:=(B i).in_chart f k r ⟨rp.le,le_of_lt hrd⟩
      have P0:P r 0=r:=by simp [P,f,axis,c30rTod5LiftArmScreen,eAxis]
      have P1:P r 1=r:=by simp [P,f,axis,c30rTod5LiftArmScreen,eAxis]
      have Pair:(P r 2,P r 3)=(A i).θ y:=by
        ext <;> simp [P,f,axis,c30rTod5LiftArmScreen,eAxis]
      obtain ⟨_,e,b,w⟩:=(B i).real (P r) live (P0.symm ▸ rp) (P1.symm ▸ rp)
      rw [P0,P1,Pair,(A i).θ.left_inv ((B i).θsource hy)] at e b w
      exact Prod.ext e (Prod.ext b w)
    exact ((((ts i).continuousOn.continuousAt ((B i).O.isOpen.mem_nhds fo)).tendsto).comp tend).congr' eqv
  let tr:=fun y:C=>triple y (axis ((A y).θ y))
  have ht(y):Tendsto (diagonal y) (𝓝[>] (0:ℝ)) (𝓝 (tr y)):=limit y y (B y).center
  have same(i y:C)(hy:y∈(B i).near):tr y=triple i (axis ((A i).θ y)):=tendsto_nhds_unique (ht y) (limit i y hy)
  refine ⟨tr,ht,same,?_⟩
  intro i
  have sub:MapsTo axis ((A i).θ '' (B i).near) ((B i).O:Set E):=by
    rintro _ ⟨y,hy,rfl⟩;exact (B i).contains ((B i).live y hy)
  apply ((ts i).comp axisS.contDiffOn sub).congr
  rintro z ⟨y,hy,rfl⟩
  simp only [Function.comp_apply,(A i).θ.left_inv ((B i).θsource hy)]
  exact same i y hy

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_three_canonical_potentials_have_one_identical_smooth_angular_trace_on_all_original_mixed_rooms_before_or_after_attainment_of_their_zero_vertex
