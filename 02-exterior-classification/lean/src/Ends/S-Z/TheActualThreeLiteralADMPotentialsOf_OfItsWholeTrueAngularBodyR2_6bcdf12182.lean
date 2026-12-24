import C30RSeatEndsEachOriginalFullOrPartlyMissingMixedEndOwnsItsThreeLiteralSmoothSignedPotentialsAndTheirSharpQuadraticRindlerPricesOnItsActualAngularFootR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology TopologicalSpace ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.Recovery
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

/-- One original marked label, its true two-normal writers and its one set of
physical electric, magnetic, and twist potentials. One finite angular cover
and one strictly positive radius work for every word of all three fields. -/
def OriginalFiniteFullPhysicalRindlerPotentialCover
 (H:ClassificationInput (M:=M) (S:=S)){t₀:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H t₀)(Y:Ω×C→M)(κ:ℝ):Prop:=
 ∃(A:∀i:C,OriginalCountedPhysicalRindlerPatch H Y κ i)
   (B:∀i:C,OriginalLiteralSignedRindlerPotentialRoom adm (A i))
   (N:Finset C)(δ:ℝ),0<δ ∧ (∀y,∃i∈N,y∈(B i).near) ∧ (∀i∈N,δ≤(B i).d) ∧
   (∀i∈N,∀y∈(B i).near,∀r∈Ioo (0:ℝ) δ,let z:=c30rTod5LiftArmScreen ((A i).θ y)+r • (eAxis 0+eAxis 1)
    z∈(B i).O ∧ (A i).X z=Y ((r,r),y) ∧ (B i).E₀ z=adm.electric (Y ((r,r),y)) ∧
     (B i).B₀ z=adm.magnetic (Y ((r,r),y)) ∧ (B i).Ψ₀ z=adm.twist (Y ((r,r),y))) ∧
   ∀(v:C→E→ℝ), (∀i,v i=(B i).E₀ ∨ v i=(B i).B₀ ∨ v i=(B i).Ψ₀)→∀I:List Ix4,∃L≥0,
     ∀i∈N,∀y∈(B i).K,∀r∈Icc (0:ℝ) δ,
      let u:=originalMixedPhysicalCoframeWord κ 0 I (v i)
      |u (y+r • (eAxis 0+eAxis 1))-u y|≤L*r^2

theorem both_kinds_of_true_counted_two_normal_end_have_global_finite_angular_quadratic_prices_at_every_order_for_their_literal_original_ADM_potential_triple
 [CompactSpace C](H:ClassificationInput (M:=M) (S:=S)){t₀:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H t₀)(Y:Ω×C→M)
 (κ T a η:ℝ)(kp:0<κ)(tp:0<T)(rate:a=Real.exp (κ*T))(ep:0<η)
 (F:ℝ×C→C)(fc:Continuous F)(id₀:∀y,F (0,y)=y)(period:∀y,F (T,y)=y)
 (act:∀p∈truePositiveNormalSquare η,∀s:ℝ,(Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀y,
   Y ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),F (s,y))=H.flow.eval s (Y (p,y)))
 (actual:OriginalFiniteTrueAllTimeRindlerAtlas H Y κ):OriginalFiniteFullPhysicalRindlerPotentialCover H adm Y κ:=by
 classical
 obtain ⟨A,_⟩:=actual
 let B (i:C):OriginalLiteralSignedRindlerPotentialRoom adm (A i):=Classical.choice
    (each_room_of_the_actual_mixed_physical_component_has_one_signed_triple_of_its_three_ADM_potentials_with_all_its_uniform_sharp_quadratic_Rindler_prices H adm Y κ T a η kp tp rate ep F fc id₀ period act i (A i))
 obtain ⟨N,cover⟩:=isCompact_univ.elim_finite_subcover (fun i:C=>(B i).near) (fun i=>(B i).open_near) (fun y _=>mem_iUnion.mpr ⟨y,(B y).center⟩)
 have low(L:Finset C):∃δ>0,∀i∈L,δ≤(B i).d:=by
   induction L using Finset.induction_on with
   | empty=>exact ⟨1,zero_lt_one,by simp⟩
   | @insert i L _ ih=>
     obtain ⟨δ,pos,bound⟩:=ih
     refine ⟨min δ (B i).d,lt_min pos (B i).pos,?_⟩
     intro j hj;rcases Finset.mem_insert.mp hj with rfl|h
     · exact min_le_right _ _
     · exact (min_le_left _ _).trans (bound j h)
 obtain ⟨δ,dp,bd⟩:=low N
 refine ⟨A,B,N,δ,dp,?_,bd,?_,?_⟩
 · intro y;obtain ⟨i,hi,hy⟩:=mem_iUnion₂.mp (cover (mem_univ y));exact ⟨i,hi,hy⟩
 · intro i hi y hy r hr z
   have loc:z∈(B i).O:=(B i).in_chart _ ((B i).live y hy) r ⟨hr.1.le,hr.2.le.trans (bd i hi)⟩
   have coord:z 0=r ∧ z 1=r ∧ (z 2,z 3)=(A i).θ y:=by dsimp only [z];simp [c30rTod5LiftArmScreen,eAxis]
   have physical:=(B i).real z loc (coord.1.symm ▸ hr.1) (coord.2.1.symm ▸ hr.1)
   dsimp only at physical
   rw [coord.1,coord.2.1,coord.2.2,(A i).θ.left_inv ((B i).θsource hy)] at physical
   exact ⟨loc,physical⟩
 · intro v hv I
   choose L nn price using fun i:C=>(B i).price (v i) (hv i) I
   refine ⟨∑i∈N,L i,Finset.sum_nonneg (fun i _=>nn i),?_⟩
   intro i hi y hy r hr
   exact (price i y hy r ⟨hr.1,hr.2.trans (bd i hi)⟩).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _=>nn j) hi) (sq_nonneg r))

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.both_kinds_of_true_counted_two_normal_end_have_global_finite_angular_quadratic_prices_at_every_order_for_their_literal_original_ADM_potential_triple
