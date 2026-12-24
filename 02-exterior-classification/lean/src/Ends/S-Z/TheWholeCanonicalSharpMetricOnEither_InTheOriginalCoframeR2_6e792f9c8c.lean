import C30RSeatEndsTheSameGenuineMixedRindlerRoomOwnsItsActualErnstDeformedNormalFormAndFullCoframePricesAtOnceWithoutAddingTheOriginOrRechoosingThePhysicalTensorR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open TopologicalSpace Metric
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]


private theorem sameTranslates {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)(s t:ℝ)
 (X:E→M)(z:E)(sm:ContMDiffAt STModel STModel ∞ X z)(out:X z∈H.outside):
 restMassActualNativeSpacetimeTensorPull ((H.flow.eval t)∘X) (c30rGlobalSharpTensor Q s) z=
 restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s) z:=by
 funext j k
 change c30rGlobalSharpTensor Q s (H.flow.eval t (X z)) (mfderiv STModel STModel ((H.flow.eval t)∘X) z (eAxis j)) (mfderiv STModel STModel ((H.flow.eval t)∘X) z (eAxis k))=_
 rw [mfderiv_comp z ((H.metric_stationary t).1.mdifferentiable (by simp) _) (sm.mdifferentiableAt (by simp))]
 exact the_full_actual_horizontal_metric_of_the_original_physical_Ernst_triple_is_preserved_on_the_true_exterior_by_its_entire_Killing_flow_at_every_parameter Q s t (X z) out _ _

def OriginalFiniteFullAllParameterPhysicalSharpRindlerCover
 (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 (Qe:ActualNormalizedErnstPotentials H)(Y:Ω×C→M)(κ:ℝ):Prop:=
 ∃(A:∀i:C,OriginalCountedPhysicalRindlerPatch H Y κ i)(B:∀i:C,OriginalCountedSignedSharpRindlerRoom Qe adm (A i))
 (N:Finset C)(δ:ℝ),0<δ ∧ (∀y,∃i∈N,y∈(B i).near) ∧ (∀i∈N,δ≤(B i).d) ∧
 (∀i∈N,∀y∈(B i).near,∀r∈Ioo (0:ℝ) δ,let z:=c30rTod5LiftArmScreen ((A i).θ y)+r • (eAxis 0+eAxis 1)
  z∈(B i).O ∧ (A i).X z=Y ((r,r),y) ∧ ∀s∈Icc (0:ℝ) 1,∀t:ℝ,
    (B i).g s z=restMassActualNativeSpacetimeTensorPull ((H.flow.eval t)∘(A i).X) (c30rGlobalSharpTensor Qe s) z) ∧
 ∀I:List Ix4,∀k l:Ix4,∃L≥0,∀i∈N,∀s∈Icc (0:ℝ) 1,∀y∈(B i).K,∀r∈Icc (0:ℝ) δ,
   let m:ℝ:=((actualFaceBoostExponent k+actualFaceBoostExponent l:ℤ):ℝ)
   let u:=originalMixedPhysicalCoframeWord κ m I (fun z=>(B i).g s z k l)
   let z:=y+r • (eAxis 0+eAxis 1)
   (actualGraphFaceMetricSign k*actualGraphFaceMetricSign l=1→|u z-u y|≤L*r^2) ∧
   (actualGraphFaceMetricSign k*actualGraphFaceMetricSign l≠1→|u z|≤L*r)

theorem the_complete_true_angular_body_and_actual_original_stationary_action_of_either_mixed_end_pay_its_finite_all_parameter_all_time_sharp_metric_book_in_its_own_rindler_rooms
 [CompactSpace C](H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)
 (Y:Ω×C→M)(κ T η:ℝ)(kp:0<κ)(tp:0<T)(ep:0<η)
 (F:ℝ×C→C)(fc:Continuous F)(id₀:∀y,F (0,y)=y)(per:∀y,F (T,y)=y)
 (act:∀p∈truePositiveNormalSquare η,∀s:ℝ,(Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀y,
    Y ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),F (s,y))=H.flow.eval s (Y (p,y)))
 (actual:OriginalFiniteTrueAllTimeRindlerAtlas H Y κ):OriginalFiniteFullAllParameterPhysicalSharpRindlerCover H adm Qe Y κ:=by
 classical
 obtain ⟨A,_⟩:=actual
 let B(i:C):OriginalCountedSignedSharpRindlerRoom Qe adm (A i):=Classical.choice
   (the_true_wholly_or_partly_attained_mixed_rim_owns_its_signed_canonical_deformed_metric_and_its_entire_native_word_prices_on_one_and_the_same_physical_room H adm Qe qa qb qψ Y κ T η kp tp ep F fc id₀ per act i (A i))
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
   have loc:z∈(B i).O:=(B i).inside _ ((B i).cast_foot y hy) r ⟨hr.1.le,hr.2.le.trans (bd i hi)⟩
   have coord:z 0=r ∧ z 1=r ∧ (z 2,z 3)=(A i).θ y:=by dsimp only [z];simp [c30rTod5LiftArmScreen,eAxis]
   have z₀:0<z 0:=coord.1.symm ▸ hr.1
   have z₁:0<z 1:=coord.2.1.symm ▸ hr.1
   obtain ⟨reg,out,real,_,_⟩:=(A i).positive_room z ((B i).domain loc) z₀ z₁
   rw [coord.1,coord.2.1,coord.2.2,(A i).θ.left_inv ((B i).chart hy)] at real
   refine ⟨loc,real,?_⟩
   intro s hs t
   exact ((B i).physical s hs z loc z₀ z₁).trans (sameTranslates Qe s t (A i).X z reg.1 out).symm
 · intro I k l
   choose L nn price using fun i:C=>(B i).order I k l
   refine ⟨∑i∈N,L i,Finset.sum_nonneg (fun i _=>nn i),?_⟩
   intro i hi s hs y hy r hr m u z
   have h:=price i s hs y hy r ⟨hr.1,hr.2.trans (bd i hi)⟩
   have le:L i≤∑i∈N,L i:=Finset.single_le_sum (fun j _=>nn j) hi
   exact ⟨fun p=>(h.1 p).trans (mul_le_mul_of_nonneg_right le (sq_nonneg r)),fun p=>(h.2 p).trans (mul_le_mul_of_nonneg_right le hr.1)⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_complete_true_angular_body_and_actual_original_stationary_action_of_either_mixed_end_pay_its_finite_all_parameter_all_time_sharp_metric_book_in_its_own_rindler_rooms
