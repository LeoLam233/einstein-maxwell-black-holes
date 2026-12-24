import TOD2_REALIZATION_ACTUAL_BOUNDARY_CUT_CHARTED_SPACE_FROM_INTERIOR_AND_ROOT_PATCHES_R8
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_CUT_EXACT_CARTESIAN_GRAPH_R2
import TOD2_REALIZATION_KN_ACTUAL_CUT_AMBIENT_CLOSURE_TRUE_INGRESS_GRAPH_R4

/-! The actual original KN hypersurface closure, as a subtype of
its same glued ambient, has a three-dimensional half-space atlas.
Every boundary chart is the real ingoing half graph. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1580000

theorem kn_actual_original_cut_closure_has_same_ambient_halfspace_atlas
    (P:Parameters) (lo hi ρ τ:ℝ) (hl:lo<outer P) (hh:outer P<hi)
    (hρ:0<ρ) (hhi:hi≤outer P+ρ) :
    let X:=KNExteriorCarrier P
    let e:=knOriginalOnlyIngoingTransitions P lo hi hl hh
    let cut:=exteriorIncl e '' {y:X|knActualOriginalExteriorCutClock P ρ hρ y=τ}
    Nonempty (ChartedSpace (EuclideanHalfSpace 3) (closure cut:Set (Space e))) := by
  intro X e cut
  let S:=knActualShiftedCartesianOpen P
  let f:=exteriorIncl e
  let K:=KNSignedCollarCarrier lo hi
  let D:=closure cut
  let U₀:Set X:={x|knActualOriginalExteriorCutClock P ρ hρ x=τ}
  let j₀:=knActualOriginalCutGraph P ρ τ hρ
  let j:=f∘j₀
  obtain ⟨JE,JR⟩:=kn_actual_native_cut_is_one_exact_shifted_cartesian_graph P ρ τ hρ
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace SpaceTimeModel X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  have cU : IsClosed U₀:=
    isClosed_eq (kn_actual_original_exterior_cut_clock_smooth P ρ hρ).continuous continuous_const
  have F:=original_exterior_openEmbedding e
  have Q : f ⁻¹' D=U₀ := by
    change f ⁻¹' closure (f '' U₀)=_
    exact F.isOpenMap.preimage_closure_image F.injective F.continuous U₀ cU
  have JR₀ : range j₀=U₀:=JR
  have jr : range j=D∩range f := by
    rw [show j=f∘j₀ from rfl,range_comp,JR₀,←Q,image_preimage_eq_inter_range]
  have JE₀ : IsEmbedding j₀:=JE
  have Hd (x:S):j x∈D := (show j x∈D∩range f from jr ▸ mem_range_self x).1
  let J:=fun x:S=>(⟨j x,Hd x⟩:D)
  have JS : IsOpenEmbedding J :=
    original_actual_open_embedding_of_exact_relative_open_image j (F.isEmbedding.comp JE₀)
      D Hd (range f) F.isOpen_range jr
  obtain ⟨c,C⟩:=kn_actual_original_cut_ambient_closure_is_same_closed_ingress_graph P lo hi ρ τ hl hh hρ hhi
  let W:=hi-outer P
  have W0 : 0<W:=sub_pos.mpr hh
  have cap : outer P+W≤hi := by dsimp only [W];linarith only []
  let b:=outer P
  let E:=collarIncl e ()
  have EC:=original_collar_openEmbedding e ()
  have A (x:K) (_:x.2.1.val<b+W) :
      E x∈D↔b≤x.2.1.val∧x.1=(τ+c)+1*(x.2.1.val-b) := by
    simpa only [one_mul] using C x
  obtain ⟨Rd,Re⟩:=original_root_radial_graph_embedding_is_open_in_exact_relative_closure (S:=KNUnitDirection)
    lo hi b W (τ+c) 1 hl cap E EC D A
  let R:=fun (_:Unit) (z:originalBoundedClosedRadialRoom W×KNUnitDirection)=>
    (⟨E (originalRootRadialGraph lo hi b W (τ+c) 1 hl cap z),Rd z⟩:D)
  apply original_cut_relative_interior_and_root_cover_has_halfspace_atlas S J JS (fun _:Unit=>W) R (fun _=>Re)
  intro x
  by_cases xE:x.val∈range f
  · left
    obtain ⟨s,h⟩ := (show x.val∈range j from jr.symm ▸ ⟨x.property,xE⟩)
    exact ⟨s,Subtype.ext h⟩
  · right
    rcases x with ⟨x,X₀⟩
    cases x with
    | inl y => exact (xE (mem_range_self y)).elim
    | inr p =>
      rcases p with ⟨i,y,Y⟩
      cases i
      have u : b≤y.2.1.val∧y.1=τ+c+(y.2.1.val-b) :=
        (C y).mp ((collarIncl_beyond e () y Y).symm ▸ X₀)
      have v : y.2.1.val≤b:=not_lt.mp Y
      have z : y.2.1.val=b:=le_antisymm v u.1
      let q:originalBoundedClosedRadialRoom W×KNUnitDirection:=(⟨⟨0,(show (0:ℝ)≤0 from le_rfl)⟩,W0⟩,y.2.2)
      have yq : originalRootRadialGraph lo hi b W (τ+c) 1 hl cap q=y := by
        apply Prod.ext
        · change (τ+c)+1*0=y.1
          rw [z,sub_self,add_zero] at u
          simpa only [mul_zero,add_zero] using u.2.symm
        · apply Prod.ext
          · apply Subtype.ext
            change b+0=y.2.1.val
            rw [add_zero,z]
          · rfl
      refine ⟨(),q,Subtype.ext ?_⟩
      change E (originalRootRadialGraph lo hi b W (τ+c) 1 hl cap q)=_
      rw [yq]
      exact collarIncl_beyond e () y Y

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_original_cut_closure_has_same_ambient_halfspace_atlas
