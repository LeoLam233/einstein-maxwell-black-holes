import C30RSeatEndsTheGenuineStationaryAndMaterialMotionsOfEachCountedNormalizedZeroGravityWriterCommuteAndGiveItsOwnPhysicalAxialVelocitiesInTheSameFourMetricR3
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)

open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
/-- On the actual composed spacetime map the flow of the original stationary
field has unit genuine stationary time plus its original angular generator.
The radial label is fixed; the same real trajectory works for either
orientation of the source horizon. -/
theorem the_original_stationary_flow_and_its_old_generator_are_read_on_the_true_normalized_degenerate_writer_by_unit_future_time_and_the_very_same_angular_action
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)
 (up:Bool)(T:ℝ)(ch:ChartedSpace Y ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(q:ℝ×↥c.val)→TVec (V q))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N 0)
 (Γ:↥c.val→ℝ)(gp:∀x,0<Γ x)(gc:Continuous Γ)(inv:∀s x,Γ (D.P.eval s x)=Γ x)
 (Φ:↥c.val×ℝ→↥c.val)(comm:∀s t x,D.P.eval s (Φ (x,t))=Φ (D.P.eval s x,t)):
 let Q:=if up then H else H.horizonTimeReverse
 let j:=fun (r:ℝ)(p:ℝ×↥c.val)=>Q.actualExpBase (V p,r • N p)
 let G:=fun (x t:ℝ)(θ:↥c.val)=>let y:=Φ (θ,-Real.log x);j (Γ y*x) (t-1/x,y)
 ∃δ>0,∀x∈Ioo (0:ℝ) δ,∀t θ,G x t θ∈H.outside ∧
 (∀s,G x (t+s) (D.P.eval s θ)=H.flow.eval (orientedStationaryTime up s) (G x t θ)) ∧
 (∀s,G x (t+orientedStationaryTime up s) (D.P.eval (orientedStationaryTime up s) θ)=H.flow.eval s (G x t θ)) ∧
 velocity (fun s:ℝ=>G x (t+s) (D.P.eval s θ)) 0=Q.T (G x t θ):=by
 classical
 intro Q j G
 obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pos,η,ηp,flight⟩:=model
 obtain ⟨a,ap,J,jj,_,_⟩:=pos
 obtain ⟨k,co⟩:=c.property
 have ck:connectedComponent k=c.val:=co
 have geom:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 k
 letI:CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp (ck ▸ geom.2.1)
 obtain ⟨b,hb⟩:=(isCompact_range gc).bddAbove
 let B:=max 1 b
 have bp:0<B:=zero_lt_one.trans_le (le_max_left _ _)
 let w:=min η a
 have wp:0<w:=lt_min ηp ap
 refine ⟨w/B,div_pos wp bp,?_⟩
 intro x X t θ
 let y:=Φ (θ,-Real.log x)
 let r:=Γ y*x
 have h: r∈Ioo (0:ℝ) w:=by
  refine ⟨mul_pos (gp _) X.1,?_⟩
  have hh:Γ y≤B:=(hb (mem_range_self y)).trans (le_max_right _ _)
  exact (mul_le_mul_of_nonneg_right hh X.1.le).trans_lt (by rw [mul_comm];exact (lt_div_iff₀ bp).mp X.2)
 have hη:r∈Ioo (-η) η:=⟨(neg_lt_zero.mpr ηp).trans h.1,h.2.trans_le (min_le_left _ _)⟩
 have ha:r∈Ioo (0:ℝ) a:=⟨h.1,h.2.trans_le (min_le_right _ _)⟩
 have inside:j r (t-1/x,y)∈H.outside:=by
  have eq : (J ⟨r,ha⟩ (t-1/x,y)).val=j r (t-1/x,y):=jj _ _
  rw [←eq];exact (J ⟨r,ha⟩ (t-1/x,y)).property
 have same(s:ℝ):G x (t+s) (D.P.eval s θ)=j r ((t-1/x)+s,D.P.eval s y):=by
  change j (Γ (Φ (D.P.eval s θ,-Real.log x))*x) ((t+s)-1/x,Φ (D.P.eval s θ,-Real.log x))=_
  rw [←comm,inv]
  congr 2 <;>ring
 have action(s:ℝ):G x (t+s) (D.P.eval s θ)=H.flow.eval (orientedStationaryTime up s) (G x t θ):=(same s).trans ((flight r hη (t-1/x,y)).2.1 s)
 refine ⟨inside,action,?_,?_⟩
 · intro s
   have k:=action (orientedStationaryTime up s)
   simpa only [show orientedStationaryTime up (orientedStationaryTime up s)=s by cases up <;>simp [orientedStationaryTime]] using k
 · rw [funext same]
   exact (flight r hη (t-1/x,y)).2.2.1
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_stationary_flow_and_its_old_generator_are_read_on_the_true_normalized_degenerate_writer_by_unit_future_time_and_the_very_same_angular_action
