import C30RSeatEndsTheTrueSingleStationaryReturnOfTheSameMixedReferenceMakesItsThreeLiteralADMPotentialsInvariantOnTheirOwnPositiveQuadrantAsGermsAlongBothNormalAxesR2
import C30RSeatEndsEachGenuinePositiveOrPartlyMissingRindlerPatchOfTheSameCountedOriginalMixedEndOwnsThreeSmoothSignedRepresentativesOfItsUnalteredADMPotentialsAcrossBothNormalAxesR4
import C30RSeatEndsAnyActualOneSidedInvariantScalarOnItsOwnTwoNormalRoomHasTheQuadraticPhysicalRindlerRemainderInEveryOriginalCoframeWordUniformlyOnCompactPartsOfItsZeroAngularSheetR3
import C30RSeatEndsTheOriginalContinuousStationaryMotionInEveryActuallyCountedRindlerPatchSuppliesItsWholeSignedSmoothKillingFieldInThatVeryPatchEvenWhenTheTwoNormalVertexIsMissingR3
import C30RSeatEndsAnyActualSignedTwoAxisMaterialReadingOfTheOriginalStationaryMetricFieldAndGeneratorExtendsAllThreeLiteralErnstPotentialsAcrossItsPossiblyMissingCornerWithoutBoundaryTracesR3
import C30RSeatEndsARealPositiveNormalPairOfTheActualTerminalClockPaysItsOwnPeriodBoostAndCarriesTheIntrinsicRindlerModelOfItsPhysicalClockZeroCut
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology TopologicalSpace ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.Recovery
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

def OriginalTrueRindlerScalarDiagonalWordPrices (κ d:ℝ)(K:Set E)(f:E→ℝ):Prop:=
 ∀I:List Ix4,∃B≥0,∀y∈K,∀r∈Icc (0:ℝ) d,
   let u:=originalMixedPhysicalCoframeWord κ 0 I f
   |u (y+r • (eAxis 0+eAxis 1))-u y|≤B*r^2

/-- This is a local statement in the actual physical atlas of one end.
The ADM functions have one set of smooth representatives and one common,
genuine exterior half-width for all orders of their three Rindler prices. -/
structure OriginalLiteralSignedRindlerPotentialRoom
 {H:ClassificationInput (M:=M) (S:=S)}{t₀:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H t₀)
 {Y:Ω×C→M}{κ:ℝ}{i:C}(A:OriginalCountedPhysicalRindlerPatch H Y κ i) where
 O:Opens E
 near:Set C
 K:Set E
 E₀:E→ℝ
 B₀:E→ℝ
 Ψ₀:E→ℝ
 d:ℝ
 pos:0<d
 open_near:IsOpen near
 center:i∈near
 θsource:near⊆A.θ.source
 compact_foot:IsCompact K
 under:(O:Set E)⊆A.O
 contains:K⊆O
 live:∀y∈near,c30rTod5LiftArmScreen (A.θ y)∈K
 in_chart:∀y∈K,∀r∈Icc (0:ℝ) d,y+r • (eAxis 0+eAxis 1)∈O
 smooth:ContDiffOn ℝ ∞ E₀ O ∧ ContDiffOn ℝ ∞ B₀ O ∧ ContDiffOn ℝ ∞ Ψ₀ O
 real:∀z∈O,0<z 0→0<z 1→let p:=Y ((z 0,z 1),A.θ.symm (z 2,z 3)); A.X z=p ∧ E₀ z=adm.electric p ∧ B₀ z=adm.magnetic p ∧ Ψ₀ z=adm.twist p
 price:∀f:E→ℝ,f=E₀ ∨ f=B₀ ∨ f=Ψ₀→OriginalTrueRindlerScalarDiagonalWordPrices κ d K f

theorem each_room_of_the_actual_mixed_physical_component_has_one_signed_triple_of_its_three_ADM_potentials_with_all_its_uniform_sharp_quadratic_Rindler_prices
 (H:ClassificationInput (M:=M) (S:=S)){t₀:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H t₀)(Y:Ω×C→M)
 (κ T a η:ℝ)(kp:0<κ)(tp:0<T)(rate:a=Real.exp (κ*T))(ep:0<η)
 (F:ℝ×C→C)(fc:Continuous F)(id₀:∀y,F (0,y)=y)(period:∀y,F (T,y)=y)
 (act:∀p∈truePositiveNormalSquare η,∀s:ℝ,(Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀y,
   Y ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),F (s,y))=H.flow.eval s (Y (p,y)))
 (i:C)(A:OriginalCountedPhysicalRindlerPatch H Y κ i):Nonempty (OriginalLiteralSignedRindlerPotentialRoom adm A):=by
 classical
 obtain ⟨O,e,b,ψ,op,oc,sub,es,bs,ts,old⟩:=each_true_original_two_normal_end_room_extends_its_three_literal_ADM_potentials_in_its_actual_angle_and_across_both_axes_even_if_its_original_vertex_is_not_a_spacetime_event H adm Y κ η ep F fc id₀ act i A
 let W:Opens E:=⟨O,op⟩
 have gt:1<a:=rate.symm ▸ Real.one_lt_exp_iff.mpr (mul_pos kp tp)
 have pos:0<a:=zero_lt_one.trans gt
 have boost(p:Ω)(hp:p∈truePositiveNormalSquare η)(hp':(a*p.1,p.2/a)∈truePositiveNormalSquare η)(y:C):
     H.flow.eval T (Y (p,y))=Y ((a*p.1,p.2/a),y):=by
   have inv:Real.exp (-(κ*T))*p.2=p.2/a:=by rw [Real.exp_neg,←rate,div_eq_mul_inv,mul_comm]
   have right:(Real.exp (κ*T)*p.1,Real.exp (-(κ*T))*p.2)∈truePositiveNormalSquare η:=by rw [←rate,inv];exact hp'
   have q:=act p hp T right y
   rw [period,←rate,inv] at q
   exact q.symm
 let S':Ω→E:=c30rTod5LiftArmScreen
 have sc:Continuous S':=continuous_fst.smul continuous_const |>.add (continuous_snd.smul continuous_const)
 have so:IsOpen (S' ⁻¹' O):=op.preimage sc
 obtain ⟨r,rp,ball⟩:=Metric.mem_nhds_iff.mp (so.mem_nhds (show A.θ i∈S' ⁻¹' O from oc))
 let K:=S' '' Metric.closedBall (A.θ i) (r/2)
 let N:=A.θ.source ∩ A.θ ⁻¹' Metric.ball (A.θ i) (r/2)
 have inside:K⊆W:=by
   rintro z ⟨v,hv,rfl⟩;exact ball ((Metric.closedBall_subset_ball (half_lt_self rp)) hv)
 have kc:IsCompact K:=(isCompact_closedBall _ _).image sc
 have axes(z:E)(hz:z∈K):z 0=0∧z 1=0:=by
   obtain ⟨v,_,rfl⟩:=hz;simp [S',c30rTod5LiftArmScreen,eAxis]
 have rd(z:E)(hz:z∈O)(h0:0<z 0)(h1:0<z 1):e z=adm.electric (A.X z)∧b z=adm.magnetic (A.X z)∧ψ z=adm.twist (A.X z):=by
   obtain ⟨q,re,rb,rt⟩:=old z hz h0 h1
   rw [q];exact ⟨re,rb,rt⟩
 have germ(y:E)(hy:y∈K):∀ᶠ z in 𝓝 y,0<z 0→0<z 1→let w:=gncActualFourQuadrantBoostCL a z;e z=e w ∧ b z=b w ∧ ψ z=ψ w:=
   the_true_original_period_on_the_same_positive_two_normal_wedge_leaves_the_three_literal_ADM_material_potential_germs_invariant_at_every_actual_point_of_their_screen H adm Y κ T a η pos ep boost i A O op sub e b ψ rd y (inside hy) (axes y hy).1 (axes y hy).2
 have price(f:E→ℝ)(hs:ContDiffOn ℝ ∞ f W)(hf:f=e∨f=b∨f=ψ):
     ∃δ>0,(∀y∈K,∀r∈Icc (0:ℝ) δ,y+r • (eAxis 0+eAxis 1)∈W) ∧ OriginalTrueRindlerScalarDiagonalWordPrices κ δ K f:=by
   apply the_original_positive_quadrant_period_action_on_a_true_scalar_gives_the_sharp_quadratic_diagonal_error_after_every_physical_coframe_word κ a gt W K kc inside axes f hs
   intro y hy
   filter_upwards [germ y hy] with z hz
   intro h0 h1
   rcases hf with rfl|rfl|rfl
   · exact (hz h0 h1).1
   · exact (hz h0 h1).2.1
   · exact (hz h0 h1).2.2
 obtain ⟨de,dep,ine,he⟩:=price e es (Or.inl rfl)
 obtain ⟨db,dbp,_,hb⟩:=price b bs (Or.inr (Or.inl rfl))
 obtain ⟨dt,dtp,_,ht⟩:=price ψ ts (Or.inr (Or.inr rfl))
 let δ:=min de (min db dt)
 have mono(f:E→ℝ)(j:ℝ)(le:δ≤j)(h:OriginalTrueRindlerScalarDiagonalWordPrices κ j K f):
     OriginalTrueRindlerScalarDiagonalWordPrices κ δ K f:=by
   intro I;obtain ⟨M,hM,m⟩:=h I;exact ⟨M,hM,fun y hy r hr=>m y hy r ⟨hr.1,hr.2.trans le⟩⟩
 have de':δ≤de:=min_le_left _ _
 have db':δ≤db:=(min_le_right _ _).trans (min_le_left _ _)
 have dt':δ≤dt:=(min_le_right _ _).trans (min_le_right _ _)
 refine ⟨⟨W,N,K,e,b,ψ,δ,lt_min dep (lt_min dbp dtp),A.θ.continuousOn.isOpen_inter_preimage A.θ.open_source Metric.isOpen_ball,
  ⟨A.use A.center,Metric.mem_ball_self (half_pos rp)⟩,inter_subset_left,kc,sub,inside,
  fun y hy=>⟨A.θ y,Metric.ball_subset_closedBall hy.2,rfl⟩,fun y hy r hr=>ine y hy r ⟨hr.1,hr.2.trans de'⟩,
  ⟨es,bs,ts⟩,old,?_⟩⟩
 intro f hf
 rcases hf with rfl|rfl|rfl
 · exact mono _ _ de' he
 · exact mono _ _ db' hb
 · exact mono _ _ dt' ht

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_room_of_the_actual_mixed_physical_component_has_one_signed_triple_of_its_three_ADM_potentials_with_all_its_uniform_sharp_quadratic_Rindler_prices
